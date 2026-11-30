// Warren truss: exact rational solve in Java, EngFacts certificate, Lean check.
//
//   java WarrenTruss.java [PANELS]        (Java 11+ single-file launch)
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

  static int check(String root, String file) throws IOException, InterruptedException {
    Process p = new ProcessBuilder(root + "/scripts/engfacts-check", file).inheritIO().start();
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
    int good = check(root, "warren_java.json"), bad = check(root, "warren_java_tampered.json");
    boolean ok = good == 0 && bad == 1;
    System.out.println(ok ? "as expected: original verified, tampered rejected" : "UNEXPECTED checker result");
    System.exit(ok ? 0 : 1);
  }
}
