// EngFacts certificates from Java: exact rational producers, Lean check.
//
//   java WarrenTruss.java [PANELS]        (Java 17+ single-file launch)
//
// Produces a truss-equilibrium certificate (exact solve), a truss-stability
// certificate (exact inverse of the statics matrix [A | E], determinate
// trusses) and a dlti-lyapunov certificate (closed-loop double integrator).
//
// Uses arbitrary-precision BigInteger rationals, so it cannot overflow.
// A verified certificate means the stated model is mathematically consistent,
// not that a physical structure is safe. See DISCLAIMER.md.

import java.io.IOException;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.TreeSet;

public final class WarrenTruss {

  /** Exact rational number in lowest terms with positive denominator. */
  record Rat(BigInteger num, BigInteger den) {
    static final Rat ZERO = of(0), ONE = of(1);

    Rat {
      if (den.signum() == 0) throw new ArithmeticException("zero denominator");
      if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
      BigInteger g = num.gcd(den);
      if (!g.equals(BigInteger.ONE) && g.signum() != 0) { num = num.divide(g); den = den.divide(g); }
    }

    static Rat of(long n) { return new Rat(BigInteger.valueOf(n), BigInteger.ONE); }
    Rat add(Rat o) { return new Rat(num.multiply(o.den).add(o.num.multiply(den)), den.multiply(o.den)); }
    Rat sub(Rat o) { return new Rat(num.multiply(o.den).subtract(o.num.multiply(den)), den.multiply(o.den)); }
    Rat mul(Rat o) { return new Rat(num.multiply(o.num), den.multiply(o.den)); }
    Rat div(Rat o) { return new Rat(num.multiply(o.den), den.multiply(o.num)); }
    Rat neg() { return new Rat(num.negate(), den); }
    boolean isZero() { return num.signum() == 0; }
    String json() { return "{\"num\":" + num + ",\"den\":" + den + "}"; }
  }

  record Support(int node, boolean[] restrained) {}

  record Truss(Rat[][] coords, int[][] elements, Rat[][] loads, Support[] supports) {
    int n() { return coords.length; }
    int dim() { return coords[0].length; }
  }

  static Truss warren(int panels, long load) {
    int n = 2 * panels + 1;
    Rat[][] coords = new Rat[n][];
    for (int i = 0; i <= panels; i++) coords[i] = new Rat[] {Rat.of(2L * i), Rat.ZERO};
    for (int i = 0; i < panels; i++) coords[panels + 1 + i] = new Rat[] {Rat.of(2L * i + 1), Rat.ONE};
    List<int[]> el = new ArrayList<>();
    for (int i = 0; i < panels; i++) el.add(new int[] {i, i + 1});
    for (int i = 0; i + 1 < panels; i++) el.add(new int[] {panels + 1 + i, panels + 2 + i});
    for (int i = 0; i < panels; i++) {
      el.add(new int[] {i, panels + 1 + i});
      el.add(new int[] {panels + 1 + i, i + 1});
    }
    Rat[][] loads = new Rat[n][];
    for (int i = 0; i < n; i++) loads[i] = new Rat[] {Rat.ZERO, i > panels ? Rat.of(load) : Rat.ZERO};
    Support[] sup = {new Support(0, new boolean[] {true, true}), new Support(panels, new boolean[] {false, true})};
    return new Truss(coords, el.toArray(new int[0][]), loads, sup);
  }

  /** Returns {q (length m), reactions (n x d)} via exact Gauss-Jordan elimination. */
  static Object[] solve(Truss t) {
    int d = t.dim(), m = t.elements().length;
    List<int[]> dofs = new ArrayList<>();
    for (Support s : t.supports())
      for (int k = 0; k < d; k++) if (s.restrained()[k]) dofs.add(new int[] {s.node(), k});
    int N = t.n() * d;
    if (m + dofs.size() != N) throw new IllegalStateException("truss is not statically determinate");
    Rat[][] M = new Rat[N][N + 1];
    for (Rat[] row : M) Arrays.fill(row, Rat.ZERO);
    for (int e = 0; e < m; e++) {
      int u = t.elements()[e][0], v = t.elements()[e][1];
      for (int k = 0; k < d; k++) {
        M[u * d + k][e] = M[u * d + k][e].add(t.coords()[v][k].sub(t.coords()[u][k]));
        M[v * d + k][e] = M[v * d + k][e].add(t.coords()[u][k].sub(t.coords()[v][k]));
      }
    }
    for (int j = 0; j < dofs.size(); j++) M[dofs.get(j)[0] * d + dofs.get(j)[1]][m + j] = Rat.ONE;
    for (int i = 0; i < t.n(); i++) for (int k = 0; k < d; k++) M[i * d + k][N] = t.loads()[i][k].neg();
    for (int c = 0; c < N; c++) {
      int piv = c;
      while (piv < N && M[piv][c].isZero()) piv++;
      if (piv == N) throw new IllegalStateException("singular system: truss is a mechanism");
      Rat[] tmp = M[c]; M[c] = M[piv]; M[piv] = tmp;
      for (int r = 0; r < N; r++) {
        if (r == c || M[r][c].isZero()) continue;
        Rat f = M[r][c].div(M[c][c]);
        for (int j = c; j <= N; j++) M[r][j] = M[r][j].sub(f.mul(M[c][j]));
      }
    }
    Rat[] q = new Rat[m];
    for (int e = 0; e < m; e++) q[e] = M[e][N].div(M[e][e]);
    Rat[][] r = new Rat[t.n()][d];
    for (Rat[] row : r) Arrays.fill(row, Rat.ZERO);
    for (int j = 0; j < dofs.size(); j++) r[dofs.get(j)[0]][dofs.get(j)[1]] = M[m + j][N].div(M[m + j][m + j]);
    return new Object[] {q, r};
  }

  static String matrix(Rat[][] a) {
    StringBuilder s = new StringBuilder("[");
    for (int i = 0; i < a.length; i++) {
      s.append(i > 0 ? "," : "").append('[');
      for (int k = 0; k < a[i].length; k++) s.append(k > 0 ? "," : "").append(a[i][k].json());
      s.append(']');
    }
    return s.append(']').toString();
  }

  static String certificate(Truss t, Rat[] q, Rat[][] r) {
    StringBuilder s = new StringBuilder("{\"dim\":" + t.dim() + ",\"coords\":" + matrix(t.coords()) + ",\"elements\":[");
    for (int e = 0; e < q.length; e++)
      s.append(e > 0 ? "," : "").append("{\"u\":").append(t.elements()[e][0]).append(",\"v\":")
          .append(t.elements()[e][1]).append(",\"q\":").append(q[e].json()).append('}');
    s.append("],\"loads\":").append(matrix(t.loads())).append(",\"supports\":[");
    for (int j = 0; j < t.supports().length; j++) {
      s.append(j > 0 ? "," : "").append("{\"node\":").append(t.supports()[j].node()).append(",\"restrained\":[");
      boolean[] f = t.supports()[j].restrained();
      for (int k = 0; k < f.length; k++) s.append(k > 0 ? "," : "").append(f[k]);
      s.append("]}");
    }
    return s.append("],\"reactions\":").append(matrix(r)).append('}').toString();
  }

  static String vector(Rat[] v) {
    StringBuilder s = new StringBuilder("[");
    for (int i = 0; i < v.length; i++) s.append(i > 0 ? "," : "").append(v[i].json());
    return s.append(']').toString();
  }

  static Rat[][] zeros(int r, int c) {
    Rat[][] z = new Rat[r][c];
    for (Rat[] row : z) Arrays.fill(row, Rat.ZERO);
    return z;
  }

  /** Exact inverse by Gauss-Jordan elimination. */
  static Rat[][] inverse(Rat[][] a) {
    int n = a.length;
    Rat[][] m = zeros(n, 2 * n);
    for (int i = 0; i < n; i++) { System.arraycopy(a[i], 0, m[i], 0, n); m[i][n + i] = Rat.ONE; }
    for (int c = 0; c < n; c++) {
      int piv = c;
      while (piv < n && m[piv][c].isZero()) piv++;
      if (piv == n) throw new ArithmeticException("singular matrix");
      Rat[] tmp = m[c]; m[c] = m[piv]; m[piv] = tmp;
      Rat p = m[c][c];
      for (int j = 0; j < 2 * n; j++) m[c][j] = m[c][j].div(p);
      for (int r = 0; r < n; r++) {
        if (r == c || m[r][c].isZero()) continue;
        Rat f = m[r][c];
        for (int j = 0; j < 2 * n; j++) m[r][j] = m[r][j].sub(f.mul(m[c][j]));
      }
    }
    Rat[][] inv = new Rat[n][];
    for (int i = 0; i < n; i++) inv[i] = Arrays.copyOfRange(m[i], n, 2 * n);
    return inv;
  }

  static Rat[][] matmul(Rat[][] x, Rat[][] y) {
    Rat[][] z = zeros(x.length, y[0].length);
    for (int i = 0; i < x.length; i++)
      for (int k = 0; k < y.length; k++)
        for (int j = 0; j < y[0].length; j++) z[i][j] = z[i][j].add(x[i][k].mul(y[k][j]));
    return z;
  }

  static Rat[][] transpose(Rat[][] x) {
    Rat[][] t = new Rat[x[0].length][x.length];
    for (int i = 0; i < x.length; i++) for (int j = 0; j < x[0].length; j++) t[j][i] = x[i][j];
    return t;
  }

  static String supports(Truss t) {
    StringBuilder s = new StringBuilder("[");
    for (int j = 0; j < t.supports().length; j++) {
      s.append(j > 0 ? "," : "").append("{\"node\":").append(t.supports()[j].node()).append(",\"restrained\":[");
      boolean[] f = t.supports()[j].restrained();
      for (int k = 0; k < f.length; k++) s.append(k > 0 ? "," : "").append(f[k]);
      s.append("]}");
    }
    return s.append(']').toString();
  }

  /** Stability certificate: G = S^{-1} for S = [A | E] (determinate trusses). */
  static String stabilityCertificate(Truss t) {
    int d = t.dim(), m = t.elements().length, n = t.coords().length, size = n * d;
    TreeSet<Integer> set = new TreeSet<>();
    for (Support sp : t.supports())
      for (int k = 0; k < d; k++) if (sp.restrained()[k]) set.add(sp.node() * d + k);
    List<Integer> rdofs = new ArrayList<>(set);  // sorted by node * d + k
    if (m + rdofs.size() != size)
      throw new IllegalStateException("this producer handles determinate trusses (m + r = d n)");
    Rat[][] S = zeros(size, size);
    for (int e = 0; e < m; e++) {
      int u = t.elements()[e][0], v = t.elements()[e][1];
      for (int k = 0; k < d; k++) {
        S[u * d + k][e] = S[u * d + k][e].add(t.coords()[v][k].sub(t.coords()[u][k]));
        S[v * d + k][e] = S[v * d + k][e].add(t.coords()[u][k].sub(t.coords()[v][k]));
      }
    }
    for (int j = 0; j < rdofs.size(); j++) S[rdofs.get(j)][m + j] = Rat.ONE;
    Rat[][] G = inverse(S);
    StringBuilder s = new StringBuilder("{\"kind\":\"truss-stability\",\"dim\":" + d + ",\"coords\":"
        + matrix(t.coords()) + ",\"elements\":[");
    for (int e = 0; e < m; e++)
      s.append(e > 0 ? "," : "").append("{\"u\":").append(t.elements()[e][0]).append(",\"v\":")
          .append(t.elements()[e][1]).append('}');
    return s.append("],\"supports\":").append(supports(t)).append(",\"rightInverse\":").append(matrix(G))
        .append('}').toString();
  }

  /** Rank of a small rational matrix (Gaussian elimination). */
  static int rank(List<Rat[]> rows0) {
    Rat[][] M = new Rat[rows0.size()][];
    for (int i = 0; i < M.length; i++) M[i] = rows0.get(i).clone();
    int r = 0, cols = M.length == 0 ? 0 : M[0].length;
    for (int c = 0; c < cols && r < M.length; c++) {
      int piv = r;
      while (piv < M.length && M[piv][c].isZero()) piv++;
      if (piv == M.length) continue;
      Rat[] tmp = M[r]; M[r] = M[piv]; M[piv] = tmp;
      for (int i = r + 1; i < M.length; i++) {
        if (M[i][c].isZero()) continue;
        Rat f = M[i][c].div(M[r][c]);
        for (int j = c; j < cols; j++) M[i][j] = M[i][j].sub(f.mul(M[r][j]));
      }
      r++;
    }
    return r;
  }

  static boolean independent(List<Rat[]> rows, Rat[] extra) {
    List<Rat[]> all = new ArrayList<>(rows);
    all.add(extra);
    return rank(all) == all.size();
  }

  record Con(String json, Rat[] row) {}

  /**
   * Greedy Henneberg-type assembly, same search as assembly_sequence in
   * examples/python/engfacts_cert.py: from the ground (fixed directions =
   * supports) or, with rigidBase, relative to d(d+1)/2 base directions.
   * Returns the JSON fragment ,"assembly":[...] (and ,"base":[...]) or null.
   */
  static String assemblyJson(Truss t, boolean rigidBase) {
    int n = t.n(), d = t.dim(), D = d * (d + 1) / 2;
    boolean[][] restrained = new boolean[n][d];
    for (Support sp : t.supports())
      for (int k = 0; k < d; k++) if (sp.restrained()[k]) restrained[sp.node()][k] = true;
    List<Rat[][]> modes = new ArrayList<>();  // translations, then rotations x_l e_k - x_k e_l
    for (int a = 0; a < d; a++) {
      Rat[][] mode = zeros(n, d);
      for (int i = 0; i < n; i++) mode[i][a] = Rat.ONE;
      modes.add(mode);
    }
    for (int k = 0; k < d; k++)
      for (int l = k + 1; l < d; l++) {
        Rat[][] mode = zeros(n, d);
        for (int i = 0; i < n; i++) { mode[i][k] = t.coords()[i][l]; mode[i][l] = t.coords()[i][k].neg(); }
        modes.add(mode);
      }
    List<List<Integer>> incident = new ArrayList<>();
    for (int i = 0; i < n; i++) incident.add(new ArrayList<>());
    int[][] el = t.elements();
    for (int j = 0; j < el.length; j++) { incident.get(el[j][0]).add(j); incident.get(el[j][1]).add(j); }
    boolean[] placed = new boolean[n];
    int[] nPlaced = {0};
    StringBuilder steps = new StringBuilder(), base = new StringBuilder();
    List<Rat[]> baseRows = new ArrayList<>();
    java.util.ArrayDeque<Integer> work = new java.util.ArrayDeque<>();
    java.util.function.IntFunction<Rat[]> unit = k -> {
      Rat[] e = new Rat[d];
      Arrays.fill(e, Rat.ZERO);
      e[k] = Rat.ONE;
      return e;
    };
    java.util.function.IntFunction<List<Con>> heldBy = v -> {
      List<Con> cands = new ArrayList<>(), chosen = new ArrayList<>();
      if (!rigidBase)
        for (int k = 0; k < d; k++) if (restrained[v][k]) cands.add(new Con("{\"direction\":" + k + "}", unit.apply(k)));
      for (int j : incident.get(v)) {
        int w = el[j][0] == v ? el[j][1] : el[j][0];
        if (!placed[w]) continue;
        Rat[] delta = new Rat[d];
        for (int i = 0; i < d; i++) delta[i] = t.coords()[w][i].sub(t.coords()[v][i]);
        cands.add(new Con("{\"element\":" + j + "}", delta));
      }
      for (Con c : cands) {
        List<Rat[]> rows = new ArrayList<>();
        for (Con x : chosen) rows.add(x.row());
        if (chosen.size() < d && independent(rows, c.row())) chosen.add(c);
      }
      return chosen;
    };
    java.util.function.BiConsumer<Integer, List<Con>> place = (v, chosen) -> {
      placed[v] = true;
      nPlaced[0]++;
      steps.append(steps.length() > 0 ? "," : "").append("{\"node\":").append(v).append(",\"constraints\":[");
      for (int i = 0; i < chosen.size(); i++) steps.append(i > 0 ? "," : "").append(chosen.get(i).json());
      steps.append("]}");
      for (int j : incident.get(v)) work.add(el[j][0] == v ? el[j][1] : el[j][0]);
    };
    for (int v = 0; v < n; v++) work.add(v);
    while (nPlaced[0] < n) {
      while (!work.isEmpty()) {
        int v = work.poll();
        if (placed[v]) continue;
        List<Con> chosen = heldBy.apply(v);
        if (chosen.size() == d) place.accept(v, chosen);
      }
      if (nPlaced[0] == n) break;
      if (!rigidBase) return null;
      int best = -1;
      List<Con> chosen = new ArrayList<>();
      for (int v = 0; v < n; v++) {
        if (placed[v]) continue;
        List<Con> c = heldBy.apply(v);
        if (best < 0 || c.size() > chosen.size()) { best = v; chosen = c; }
      }
      for (int k = 0; k < d && chosen.size() < d; k++) {
        Rat[] row = new Rat[modes.size()];
        for (int a = 0; a < row.length; a++) row[a] = modes.get(a)[best][k];
        List<Rat[]> rows = new ArrayList<>();
        for (Con x : chosen) rows.add(x.row());
        if (baseRows.size() < D && independent(rows, unit.apply(k)) && independent(baseRows, row)) {
          chosen.add(new Con("{\"direction\":" + k + "}", unit.apply(k)));
          base.append(base.length() > 0 ? "," : "").append("{\"node\":").append(best)
              .append(",\"direction\":").append(k).append('}');
          baseRows.add(row);
        }
      }
      if (chosen.size() < d) return null;
      place.accept(best, chosen);
    }
    if (!rigidBase) return ",\"assembly\":[" + steps + "]";
    if (baseRows.size() != D) return null;
    List<Rat[]> S = new ArrayList<>();  // rigid motions at the restrained directions: rank D needed
    for (int i = 0; i < n; i++)
      for (int k = 0; k < d; k++)
        if (restrained[i][k]) {
          Rat[] row = new Rat[modes.size()];
          for (int a = 0; a < row.length; a++) row[a] = modes.get(a)[i][k];
          S.add(row);
        }
    if (rank(S) < D) return null;
    return ",\"assembly\":[" + steps + "],\"base\":[" + base + "]";
  }

  /** Assembly certificate: d small integers per node instead of a matrix. */
  static String assemblyCertificate(Truss t) {
    String a = assemblyJson(t, false);
    if (a == null) a = assemblyJson(t, true);
    if (a == null) throw new IllegalStateException("no assembly sequence found");
    StringBuilder s = new StringBuilder("{\"kind\":\"truss-stability\",\"dim\":" + t.dim() + ",\"coords\":"
        + matrix(t.coords()) + ",\"elements\":[");
    for (int e = 0; e < t.elements().length; e++)
      s.append(e > 0 ? "," : "").append("{\"u\":").append(t.elements()[e][0]).append(",\"v\":")
          .append(t.elements()[e][1]).append('}');
    return s.append("],\"supports\":").append(supports(t)).append(a).append('}').toString();
  }

  /** Exact M = L diag(D) L^T; returns {L, D as a 1-row matrix}. */
  static Rat[][][] ldl(Rat[][] M) {
    int n = M.length;
    Rat[][] L = zeros(n, n);
    Rat[] D = new Rat[n];
    for (int i = 0; i < n; i++) L[i][i] = Rat.ONE;
    for (int j = 0; j < n; j++) {
      Rat dj = M[j][j];
      for (int k = 0; k < j; k++) dj = dj.sub(L[j][k].mul(L[j][k]).mul(D[k]));
      if (dj.num().signum() <= 0) throw new ArithmeticException("not positive definite");
      D[j] = dj;
      for (int i = j + 1; i < n; i++) {
        Rat x = M[i][j];
        for (int k = 0; k < j; k++) x = x.sub(L[i][k].mul(L[j][k]).mul(D[k]));
        L[i][j] = x.div(dj);
      }
    }
    return new Rat[][][] {L, {D}};
  }

  /** Lyapunov certificate: A^T P A - P = -I, eps = 1/2, rho = 1 - 1/(2 trace P). */
  static String lyapunovCertificate(Rat[][] A) {
    int n = A.length, size = n * n;
    Rat[][] M = zeros(size, size);
    Rat[] rhs = new Rat[size];
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) {
        int row = i * n + j;
        for (int k = 0; k < n; k++)
          for (int l = 0; l < n; l++) M[row][k * n + l] = M[row][k * n + l].add(A[k][i].mul(A[l][j]));
        M[row][row] = M[row][row].sub(Rat.ONE);
        rhs[row] = i == j ? Rat.of(-1) : Rat.ZERO;
      }
    Rat[][] Minv = inverse(M);
    Rat[][] P = zeros(n, n);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        for (int c = 0; c < size; c++) P[i][j] = P[i][j].add(Minv[i * n + j][c].mul(rhs[c]));
    Rat tr = Rat.ZERO;
    for (int i = 0; i < n; i++) tr = tr.add(P[i][i]);
    Rat eps = new Rat(BigInteger.ONE, BigInteger.TWO);
    Rat rho = Rat.ONE.sub(Rat.ONE.div(Rat.of(2).mul(tr)));
    Rat[][] AtPA = matmul(matmul(transpose(A), P), A), M1 = zeros(n, n), M2 = zeros(n, n);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) {
        M1[i][j] = P[i][j].sub(i == j ? eps : Rat.ZERO);
        M2[i][j] = rho.mul(P[i][j]).sub(AtPA[i][j]);
      }
    Rat[][][] f1 = ldl(M1), f2 = ldl(M2);
    return "{\"kind\":\"dlti-lyapunov\",\"A\":" + matrix(A) + ",\"P\":" + matrix(P) + ",\"epsilon\":"
        + eps.json() + ",\"rho\":" + rho.json() + ",\"L1\":" + matrix(f1[0]) + ",\"D1\":" + vector(f1[1][0])
        + ",\"L2\":" + matrix(f2[0]) + ",\"D2\":" + vector(f2[1][0]) + "}";
  }

  /** Closed loop A - B K of the sampled double integrator (h = 1, K = (1/4, 7/8)). */
  static Rat[][] doubleIntegratorClosedLoop() {
    Rat h = Rat.ONE, k1 = new Rat(BigInteger.ONE, BigInteger.valueOf(4)), k2 = new Rat(BigInteger.valueOf(7), BigInteger.valueOf(8));
    Rat b0 = h.mul(h).div(Rat.of(2)), b1 = h;
    return new Rat[][] {{Rat.ONE.sub(b0.mul(k1)), h.sub(b0.mul(k2))}, {Rat.ZERO.sub(b1.mul(k1)), Rat.ONE.sub(b1.mul(k2))}};
  }

  static int check(String root, String... files) throws IOException, InterruptedException {
    List<String> cmd = new ArrayList<>(List.of(root + "/scripts/engfacts-check"));
    cmd.addAll(Arrays.asList(files));
    Process p = new ProcessBuilder(cmd).inheritIO().start();
    return p.waitFor();
  }

  public static void main(String[] args) throws Exception {
    int panels = args.length > 0 ? Integer.parseInt(args[0]) : 4;
    String root = System.getenv().getOrDefault("ENGFACTS_HOME", "../..");
    Truss t = warren(panels, -10);
    Object[] sol = solve(t);
    Rat[] q = (Rat[]) sol[0];
    Rat[][] r = (Rat[][]) sol[1];
    Files.writeString(Path.of("warren_java.json"), certificate(t, q, r));
    q[0] = q[0].add(Rat.ONE);  // tamper with one force density
    Files.writeString(Path.of("warren_java_tampered.json"), certificate(t, q, r));
    Files.writeString(Path.of("warren_java_stability.json"), stabilityCertificate(t));
    Files.writeString(Path.of("warren_java_assembly.json"), assemblyCertificate(t));
    Files.writeString(Path.of("lyapunov_java.json"), lyapunovCertificate(doubleIntegratorClosedLoop()));
    int good = check(root, "warren_java.json", "warren_java_stability.json", "warren_java_assembly.json",
        "lyapunov_java.json");
    int bad = check(root, "warren_java_tampered.json");
    boolean ok = good == 0 && bad == 1;
    System.out.println(ok ? "as expected: equilibrium, stability (inverse and assembly) and Lyapunov certificates verified,"
        + " tampered rejected"
        : "UNEXPECTED checker result");
    System.exit(ok ? 0 : 1);
  }
}
