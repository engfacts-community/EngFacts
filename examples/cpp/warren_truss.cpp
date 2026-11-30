// Warren truss: exact rational solve in C++17, EngFacts certificate, Lean check.
//
//   make && ./warren_truss [PANELS]
//
// The solver (the untrusted, "imperative" part) uses 64-bit rationals with
// overflow detection. The Lean checker (`scripts/engfacts-check`) then verifies
// the emitted certificate independently. A tampered copy shows the rejection path.
//
// A verified certificate means the stated model is mathematically consistent,
// not that a physical structure is safe. See DISCLAIMER.md.

#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <sys/wait.h>
#include <utility>
#include <vector>

struct Rat {
  int64_t num = 0, den = 1;  // invariant: den > 0, gcd(num, den) = 1
  Rat() = default;
  Rat(int64_t n, int64_t d = 1) {
    if (d == 0) throw std::domain_error("zero denominator");
    __int128 nn = n, dd = d;
    if (dd < 0) { nn = -nn; dd = -dd; }
    set(nn, dd);
  }
  void set(__int128 n, __int128 d) {
    __int128 a = n < 0 ? -n : n, b = d;
    while (b != 0) { __int128 t = a % b; a = b; b = t; }
    if (a > 1) { n /= a; d /= a; }
    if (n > INT64_MAX || n < INT64_MIN || d > INT64_MAX)
      throw std::overflow_error("rational overflow: use a bignum rational type");
    num = static_cast<int64_t>(n); den = static_cast<int64_t>(d);
  }
  static Rat make(__int128 n, __int128 d) { Rat r; if (d < 0) { n = -n; d = -d; } r.set(n, d); return r; }
  friend Rat operator+(Rat a, Rat b) { return make((__int128)a.num * b.den + (__int128)b.num * a.den, (__int128)a.den * b.den); }
  friend Rat operator-(Rat a, Rat b) { return make((__int128)a.num * b.den - (__int128)b.num * a.den, (__int128)a.den * b.den); }
  friend Rat operator*(Rat a, Rat b) { return make((__int128)a.num * b.num, (__int128)a.den * b.den); }
  friend Rat operator/(Rat a, Rat b) {
    if (b.num == 0) throw std::domain_error("division by zero");
    return make((__int128)a.num * b.den, (__int128)a.den * b.num);
  }
  Rat operator-() const { return make(-(__int128)num, den); }
  bool isZero() const { return num == 0; }
  std::string json() const {
    std::ostringstream s; s << "{\"num\":" << num << ",\"den\":" << den << "}"; return s.str();
  }
};

struct Support { int node; std::vector<bool> restrained; };

struct Truss {
  std::vector<std::vector<Rat>> coords, loads;
  std::vector<std::pair<int, int>> elements;
  std::vector<Support> supports;
  int n() const { return (int)coords.size(); }
  int dim() const { return coords.empty() ? 0 : (int)coords[0].size(); }
};

Truss warren(int panels, int64_t load = -10) {
  Truss t;
  for (int i = 0; i <= panels; ++i) t.coords.push_back({Rat(2 * i), Rat(0)});
  for (int i = 0; i < panels; ++i) t.coords.push_back({Rat(2 * i + 1), Rat(1)});
  auto top = [&](int i) { return panels + 1 + i; };
  for (int i = 0; i < panels; ++i) t.elements.push_back({i, i + 1});
  for (int i = 0; i + 1 < panels; ++i) t.elements.push_back({top(i), top(i + 1)});
  for (int i = 0; i < panels; ++i) { t.elements.push_back({i, top(i)}); t.elements.push_back({top(i), i + 1}); }
  t.loads.assign(t.n(), {Rat(0), Rat(0)});
  for (int i = 0; i < panels; ++i) t.loads[top(i)] = {Rat(0), Rat(load)};
  t.supports = {{0, {true, true}}, {panels, {false, true}}};
  return t;
}

// Unknowns: q_0..q_{m-1}, then one reaction per restrained DOF.
std::pair<std::vector<Rat>, std::vector<std::vector<Rat>>> solve(const Truss& t) {
  const int d = t.dim(), m = (int)t.elements.size();
  std::vector<std::pair<int, int>> dofs;
  for (auto& s : t.supports)
    for (int k = 0; k < d; ++k)
      if (s.restrained[k]) dofs.push_back({s.node, k});
  const int N = t.n() * d;
  if (m + (int)dofs.size() != N) throw std::runtime_error("truss is not statically determinate");
  std::vector<std::vector<Rat>> M(N, std::vector<Rat>(N + 1));
  for (int e = 0; e < m; ++e) {
    auto [u, v] = t.elements[e];
    for (int k = 0; k < d; ++k) {
      M[u * d + k][e] = M[u * d + k][e] + (t.coords[v][k] - t.coords[u][k]);
      M[v * d + k][e] = M[v * d + k][e] + (t.coords[u][k] - t.coords[v][k]);
    }
  }
  for (int j = 0; j < (int)dofs.size(); ++j) M[dofs[j].first * d + dofs[j].second][m + j] = Rat(1);
  for (int i = 0; i < t.n(); ++i)
    for (int k = 0; k < d; ++k) M[i * d + k][N] = -t.loads[i][k];
  for (int c = 0; c < N; ++c) {  // Gauss-Jordan elimination
    int piv = c;
    while (piv < N && M[piv][c].isZero()) ++piv;
    if (piv == N) throw std::runtime_error("singular system: truss is a mechanism");
    std::swap(M[c], M[piv]);
    for (int r = 0; r < N; ++r) {
      if (r == c || M[r][c].isZero()) continue;
      Rat f = M[r][c] / M[c][c];
      for (int j = c; j <= N; ++j) M[r][j] = M[r][j] - f * M[c][j];
    }
  }
  std::vector<Rat> q(m);
  for (int e = 0; e < m; ++e) q[e] = M[e][N] / M[e][e];
  std::vector<std::vector<Rat>> r(t.n(), std::vector<Rat>(d));
  for (int j = 0; j < (int)dofs.size(); ++j) r[dofs[j].first][dofs[j].second] = M[m + j][N] / M[m + j][m + j];
  return {q, r};
}

std::string matrixJson(const std::vector<std::vector<Rat>>& a) {
  std::string s = "[";
  for (size_t i = 0; i < a.size(); ++i) {
    s += (i ? "," : "") + std::string("[");
    for (size_t k = 0; k < a[i].size(); ++k) s += (k ? "," : "") + a[i][k].json();
    s += "]";
  }
  return s + "]";
}

std::string certificate(const Truss& t, const std::vector<Rat>& q, const std::vector<std::vector<Rat>>& r) {
  std::string s = "{\"dim\":" + std::to_string(t.dim()) + ",\"coords\":" + matrixJson(t.coords) + ",\"elements\":[";
  for (size_t e = 0; e < t.elements.size(); ++e)
    s += (e ? "," : "") + std::string("{\"u\":") + std::to_string(t.elements[e].first) +
         ",\"v\":" + std::to_string(t.elements[e].second) + ",\"q\":" + q[e].json() + "}";
  s += "],\"loads\":" + matrixJson(t.loads) + ",\"supports\":[";
  for (size_t j = 0; j < t.supports.size(); ++j) {
    s += (j ? "," : "") + std::string("{\"node\":") + std::to_string(t.supports[j].node) + ",\"restrained\":[";
    for (size_t k = 0; k < t.supports[j].restrained.size(); ++k)
      s += (k ? "," : "") + std::string(t.supports[j].restrained[k] ? "true" : "false");
    s += "]}";
  }
  return s + "],\"reactions\":" + matrixJson(r) + "}";
}

int main(int argc, char** argv) {
  const int panels = argc > 1 ? std::atoi(argv[1]) : 4;
  const char* home = std::getenv("ENGFACTS_HOME");
  const std::string root = home ? home : "../..";
  try {
    Truss t = warren(panels);
    auto [q, r] = solve(t);
    std::ofstream("warren_cpp.json") << certificate(t, q, r);
    q[0] = q[0] + Rat(1);  // tamper with one force density
    std::ofstream("warren_cpp_tampered.json") << certificate(t, q, r);
  } catch (const std::exception& e) {
    std::cerr << "solver error: " << e.what() << "\n";
    return 2;
  }
  const std::string checker = root + "/scripts/engfacts-check";
  int good = std::system((checker + " warren_cpp.json").c_str());
  int bad = std::system((checker + " warren_cpp_tampered.json").c_str());
  bool ok = WIFEXITED(good) && WEXITSTATUS(good) == 0 && WIFEXITED(bad) && WEXITSTATUS(bad) == 1;
  std::cout << (ok ? "as expected: original verified, tampered rejected\n" : "UNEXPECTED checker result\n");
  return ok ? 0 : 1;
}
