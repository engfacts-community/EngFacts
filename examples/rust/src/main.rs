//! EngFacts certificates from Rust: exact rational producers, Lean check.
//!
//!     cargo run --release -- [PANELS]
//!
//! Produces a truss-equilibrium certificate (exact solve), a truss-stability
//! certificate (exact inverse of the statics matrix [A | E], determinate
//! trusses) and a dlti-lyapunov certificate (closed-loop double integrator).
//!
//! No external crates: a small `i128` rational with checked arithmetic (panics
//! on overflow instead of silently wrapping). The Lean checker independently
//! verifies the certificate; a tampered copy shows the rejection path.
//!
//! A verified certificate means the stated model is mathematically consistent,
//! not that a physical structure is safe. See DISCLAIMER.md.

use std::fmt::Write as _;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::process::Command;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128, // > 0, gcd(num, den) = 1
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Rat {
    fn new(num: i128, den: i128) -> Rat {
        assert!(den != 0, "zero denominator");
        let s = if den < 0 { -1 } else { 1 };
        let g = gcd(num, den).max(1);
        Rat { num: s * num / g, den: s * den / g }
    }
    fn int(n: i128) -> Rat {
        Rat { num: n, den: 1 }
    }
    fn is_zero(self) -> bool {
        self.num == 0
    }
    fn json(self) -> String {
        format!("{{\"num\":{},\"den\":{}}}", self.num, self.den)
    }
}

const OVF: &str = "rational overflow: use a bignum rational type";

impl Add for Rat {
    type Output = Rat;
    fn add(self, o: Rat) -> Rat {
        let n = self.num.checked_mul(o.den).and_then(|a| o.num.checked_mul(self.den).and_then(|b| a.checked_add(b)));
        Rat::new(n.expect(OVF), self.den.checked_mul(o.den).expect(OVF))
    }
}
impl Neg for Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        Rat { num: -self.num, den: self.den }
    }
}
impl Sub for Rat {
    type Output = Rat;
    fn sub(self, o: Rat) -> Rat {
        self + (-o)
    }
}
impl Mul for Rat {
    type Output = Rat;
    fn mul(self, o: Rat) -> Rat {
        Rat::new(self.num.checked_mul(o.num).expect(OVF), self.den.checked_mul(o.den).expect(OVF))
    }
}
impl Div for Rat {
    type Output = Rat;
    fn div(self, o: Rat) -> Rat {
        assert!(!o.is_zero(), "division by zero");
        Rat::new(self.num.checked_mul(o.den).expect(OVF), self.den.checked_mul(o.num).expect(OVF))
    }
}

struct Truss {
    coords: Vec<Vec<Rat>>,
    elements: Vec<(usize, usize)>,
    loads: Vec<Vec<Rat>>,
    supports: Vec<(usize, Vec<bool>)>,
}

fn warren(panels: usize, load: i128) -> Truss {
    let top = |i: usize| panels + 1 + i;
    let mut coords: Vec<Vec<Rat>> = (0..=panels).map(|i| vec![Rat::int(2 * i as i128), Rat::int(0)]).collect();
    coords.extend((0..panels).map(|i| vec![Rat::int(2 * i as i128 + 1), Rat::int(1)]));
    let mut elements: Vec<(usize, usize)> = (0..panels).map(|i| (i, i + 1)).collect();
    elements.extend((0..panels.saturating_sub(1)).map(|i| (top(i), top(i + 1))));
    for i in 0..panels {
        elements.push((i, top(i)));
        elements.push((top(i), i + 1));
    }
    let mut loads = vec![vec![Rat::int(0); 2]; coords.len()];
    for i in 0..panels {
        loads[top(i)][1] = Rat::int(load);
    }
    let supports = vec![(0, vec![true, true]), (panels, vec![false, true])];
    Truss { coords, elements, loads, supports }
}

/// Exact Gauss-Jordan solve. Unknowns: force densities, then one reaction per restrained DOF.
fn solve(t: &Truss) -> Result<(Vec<Rat>, Vec<Vec<Rat>>), String> {
    let (n, d, m) = (t.coords.len(), t.coords[0].len(), t.elements.len());
    let dofs: Vec<(usize, usize)> = t
        .supports
        .iter()
        .flat_map(|(node, f)| f.iter().enumerate().filter(|(_, &b)| b).map(move |(k, _)| (*node, k)))
        .collect();
    let big_n = n * d;
    if m + dofs.len() != big_n {
        return Err("truss is not statically determinate".into());
    }
    let mut a = vec![vec![Rat::int(0); big_n + 1]; big_n];
    for (e, &(u, v)) in t.elements.iter().enumerate() {
        for k in 0..d {
            a[u * d + k][e] = a[u * d + k][e] + (t.coords[v][k] - t.coords[u][k]);
            a[v * d + k][e] = a[v * d + k][e] + (t.coords[u][k] - t.coords[v][k]);
        }
    }
    for (j, &(i, k)) in dofs.iter().enumerate() {
        a[i * d + k][m + j] = Rat::int(1);
    }
    for i in 0..n {
        for k in 0..d {
            a[i * d + k][big_n] = -t.loads[i][k];
        }
    }
    for c in 0..big_n {
        let piv = (c..big_n).find(|&r| !a[r][c].is_zero()).ok_or("singular system: truss is a mechanism")?;
        a.swap(c, piv);
        for r in 0..big_n {
            if r != c && !a[r][c].is_zero() {
                let f = a[r][c] / a[c][c];
                for j in c..=big_n {
                    a[r][j] = a[r][j] - f * a[c][j];
                }
            }
        }
    }
    let q = (0..m).map(|e| a[e][big_n] / a[e][e]).collect();
    let mut r = vec![vec![Rat::int(0); d]; n];
    for (j, &(i, k)) in dofs.iter().enumerate() {
        r[i][k] = a[m + j][big_n] / a[m + j][m + j];
    }
    Ok((q, r))
}

fn matrix(a: &[Vec<Rat>]) -> String {
    let rows: Vec<String> =
        a.iter().map(|row| format!("[{}]", row.iter().map(|x| x.json()).collect::<Vec<_>>().join(","))).collect();
    format!("[{}]", rows.join(","))
}

fn certificate(t: &Truss, q: &[Rat], r: &[Vec<Rat>]) -> String {
    let mut s = format!("{{\"dim\":{},\"coords\":{},\"elements\":[", t.coords[0].len(), matrix(&t.coords));
    for (e, &(u, v)) in t.elements.iter().enumerate() {
        let _ = write!(s, "{}{{\"u\":{},\"v\":{},\"q\":{}}}", if e > 0 { "," } else { "" }, u, v, q[e].json());
    }
    let sup: Vec<String> = t
        .supports
        .iter()
        .map(|(node, f)| {
            let flags: Vec<String> = f.iter().map(|b| b.to_string()).collect();
            format!("{{\"node\":{},\"restrained\":[{}]}}", node, flags.join(","))
        })
        .collect();
    let _ = write!(s, "],\"loads\":{},\"supports\":[{}],\"reactions\":{}}}", matrix(&t.loads), sup.join(","), matrix(r));
    s
}

type Mat = Vec<Vec<Rat>>;

fn vector(v: &[Rat]) -> String {
    format!("[{}]", v.iter().map(|x| x.json()).collect::<Vec<_>>().join(","))
}

/// Exact inverse by Gauss-Jordan elimination.
fn inverse(a: &[Vec<Rat>]) -> Result<Mat, String> {
    let n = a.len();
    let mut m: Mat = a
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.extend((0..n).map(|j| Rat::int((i == j) as i128)));
            r
        })
        .collect();
    for c in 0..n {
        let piv = (c..n).find(|&r| !m[r][c].is_zero()).ok_or("singular matrix")?;
        m.swap(c, piv);
        let p = m[c][c];
        for j in 0..2 * n {
            m[c][j] = m[c][j] / p;
        }
        for r in 0..n {
            if r != c && !m[r][c].is_zero() {
                let f = m[r][c];
                for j in 0..2 * n {
                    m[r][j] = m[r][j] - f * m[c][j];
                }
            }
        }
    }
    Ok(m.into_iter().map(|row| row[n..].to_vec()).collect())
}

fn matmul(x: &[Vec<Rat>], y: &[Vec<Rat>]) -> Mat {
    let mut z = vec![vec![Rat::int(0); y[0].len()]; x.len()];
    for i in 0..x.len() {
        for k in 0..y.len() {
            for j in 0..y[0].len() {
                z[i][j] = z[i][j] + x[i][k] * y[k][j];
            }
        }
    }
    z
}

fn transpose(x: &[Vec<Rat>]) -> Mat {
    (0..x[0].len()).map(|j| x.iter().map(|row| row[j]).collect()).collect()
}

fn supports_json(t: &Truss) -> String {
    let sup: Vec<String> = t
        .supports
        .iter()
        .map(|(node, f)| {
            let flags: Vec<String> = f.iter().map(|b| b.to_string()).collect();
            format!("{{\"node\":{},\"restrained\":[{}]}}", node, flags.join(","))
        })
        .collect();
    format!("[{}]", sup.join(","))
}

/// Stability certificate: G = S^{-1} for S = [A | E] (determinate trusses).
fn stability_certificate(t: &Truss) -> Result<String, String> {
    let (n, d, m) = (t.coords.len(), t.coords[0].len(), t.elements.len());
    let mut rdofs: Vec<usize> = t
        .supports
        .iter()
        .flat_map(|(node, f)| f.iter().enumerate().filter(|(_, &b)| b).map(move |(k, _)| node * d + k))
        .collect();
    rdofs.sort_unstable();
    rdofs.dedup();
    let size = n * d;
    if m + rdofs.len() != size {
        return Err("this producer handles determinate trusses (m + r = d n)".into());
    }
    let mut s_mat = vec![vec![Rat::int(0); size]; size];
    for (e, &(u, v)) in t.elements.iter().enumerate() {
        for k in 0..d {
            s_mat[u * d + k][e] = s_mat[u * d + k][e] + (t.coords[v][k] - t.coords[u][k]);
            s_mat[v * d + k][e] = s_mat[v * d + k][e] + (t.coords[u][k] - t.coords[v][k]);
        }
    }
    for (j, &dof) in rdofs.iter().enumerate() {
        s_mat[dof][m + j] = Rat::int(1);
    }
    let g = inverse(&s_mat)?;
    let elems: Vec<String> = t.elements.iter().map(|&(u, v)| format!("{{\"u\":{u},\"v\":{v}}}")).collect();
    Ok(format!(
        "{{\"kind\":\"truss-stability\",\"dim\":{},\"coords\":{},\"elements\":[{}],\"supports\":{},\"rightInverse\":{}}}",
        d,
        matrix(&t.coords),
        elems.join(","),
        supports_json(t),
        matrix(&g)
    ))
}

/// Rank of a small rational matrix (Gaussian elimination).
fn rank(rows: &[Vec<Rat>]) -> usize {
    let mut m: Mat = rows.to_vec();
    let cols = m.first().map_or(0, |r| r.len());
    let mut r = 0;
    for c in 0..cols {
        if r == m.len() {
            break;
        }
        let Some(piv) = (r..m.len()).find(|&i| !m[i][c].is_zero()) else { continue };
        m.swap(r, piv);
        for i in r + 1..m.len() {
            if m[i][c].is_zero() {
                continue;
            }
            let f = m[i][c] / m[r][c];
            for j in c..cols {
                m[i][j] = m[i][j] - f * m[r][j];
            }
        }
        r += 1;
    }
    r
}

fn independent(rows: &[Vec<Rat>], extra: &[Rat]) -> bool {
    let mut all = rows.to_vec();
    all.push(extra.to_vec());
    rank(&all) == all.len()
}

/// Constraints holding node `v` (JSON fragment, direction row), chosen greedily.
fn held_by(t: &Truss, v: usize, rigid_base: bool, restrained: &[Vec<bool>], incident: &[Vec<usize>],
           placed: &[bool]) -> Vec<(String, Vec<Rat>)> {
    let d = t.coords[0].len();
    let unit = |k: usize| (0..d).map(|i| Rat::int((i == k) as i128)).collect::<Vec<_>>();
    let mut cands: Vec<(String, Vec<Rat>)> = Vec::new();
    if !rigid_base {
        for k in 0..d {
            if restrained[v][k] {
                cands.push((format!("{{\"direction\":{k}}}"), unit(k)));
            }
        }
    }
    for &j in &incident[v] {
        let (a, b) = t.elements[j];
        let w = if a == v { b } else { a };
        if placed[w] {
            let delta = (0..d).map(|i| t.coords[w][i] - t.coords[v][i]).collect();
            cands.push((format!("{{\"element\":{j}}}"), delta));
        }
    }
    let mut chosen: Vec<(String, Vec<Rat>)> = Vec::new();
    for c in cands {
        let rows: Mat = chosen.iter().map(|x| x.1.clone()).collect();
        if chosen.len() < d && independent(&rows, &c.1) {
            chosen.push(c);
        }
    }
    chosen
}

/// Greedy Henneberg-type assembly, same search as `assembly_sequence` in
/// examples/python/engfacts_cert.py: from the ground (fixed directions =
/// supports) or, with `rigid_base`, relative to d(d+1)/2 base directions.
/// Returns the JSON fragment `,"assembly":[...]` (and `,"base":[...]`).
fn assembly_json(t: &Truss, rigid_base: bool) -> Option<String> {
    let (n, d) = (t.coords.len(), t.coords[0].len());
    let big_d = d * (d + 1) / 2;
    let mut restrained = vec![vec![false; d]; n];
    for (node, f) in &t.supports {
        for k in 0..d {
            restrained[*node][k] |= f[k];
        }
    }
    // rigid motions: translations e_a, then rotations x_l e_k - x_k e_l (k < l)
    let mut modes: Vec<Mat> = Vec::new();
    for a in 0..d {
        modes.push((0..n).map(|_| (0..d).map(|k| Rat::int((k == a) as i128)).collect()).collect());
    }
    for k in 0..d {
        for l in k + 1..d {
            let mut mode = vec![vec![Rat::int(0); d]; n];
            for i in 0..n {
                mode[i][k] = t.coords[i][l];
                mode[i][l] = -t.coords[i][k];
            }
            modes.push(mode);
        }
    }
    let mut incident = vec![Vec::new(); n];
    for (j, &(a, b)) in t.elements.iter().enumerate() {
        incident[a].push(j);
        incident[b].push(j);
    }
    let mut placed = vec![false; n];
    let mut n_placed = 0;
    let (mut steps, mut base): (Vec<String>, Vec<String>) = (Vec::new(), Vec::new());
    let mut base_rows: Mat = Vec::new();
    let mut work: std::collections::VecDeque<usize> = (0..n).collect();
    let unit = |k: usize| (0..d).map(|i| Rat::int((i == k) as i128)).collect::<Vec<_>>();
    let mut place = |v: usize, chosen: &[(String, Vec<Rat>)], placed: &mut Vec<bool>,
                     work: &mut std::collections::VecDeque<usize>| {
        placed[v] = true;
        let cs: Vec<String> = chosen.iter().map(|c| c.0.clone()).collect();
        steps.push(format!("{{\"node\":{v},\"constraints\":[{}]}}", cs.join(",")));
        for &j in &incident[v] {
            let (a, b) = t.elements[j];
            work.push_back(if a == v { b } else { a });
        }
    };
    while n_placed < n {
        while let Some(v) = work.pop_front() {
            if placed[v] {
                continue;
            }
            let chosen = held_by(t, v, rigid_base, &restrained, &incident, &placed);
            if chosen.len() == d {
                place(v, &chosen, &mut placed, &mut work);
                n_placed += 1;
            }
        }
        if n_placed == n {
            break;
        }
        if !rigid_base {
            return None;
        }
        let mut best: Option<(usize, Vec<(String, Vec<Rat>)>)> = None;
        for v in (0..n).filter(|&v| !placed[v]) {
            let c = held_by(t, v, rigid_base, &restrained, &incident, &placed);
            if best.as_ref().map_or(true, |b| c.len() > b.1.len()) {
                best = Some((v, c));
            }
        }
        let (v, mut chosen) = best?;
        for k in 0..d {
            if chosen.len() == d {
                break;
            }
            let row: Vec<Rat> = modes.iter().map(|mode| mode[v][k]).collect();
            let rows: Mat = chosen.iter().map(|x| x.1.clone()).collect();
            if base_rows.len() < big_d && independent(&rows, &unit(k)) && independent(&base_rows, &row) {
                chosen.push((format!("{{\"direction\":{k}}}"), unit(k)));
                base.push(format!("{{\"node\":{v},\"direction\":{k}}}"));
                base_rows.push(row);
            }
        }
        if chosen.len() < d {
            return None;
        }
        place(v, &chosen, &mut placed, &mut work);
        n_placed += 1;
    }
    if !rigid_base {
        return Some(format!(",\"assembly\":[{}]", steps.join(",")));
    }
    if base_rows.len() != big_d {
        return None;
    }
    // rigid motions at the restrained directions must have rank D
    let mut s_rows: Mat = Vec::new();
    for i in 0..n {
        for k in 0..d {
            if restrained[i][k] {
                s_rows.push(modes.iter().map(|mode| mode[i][k]).collect());
            }
        }
    }
    if rank(&s_rows) < big_d {
        return None;
    }
    Some(format!(",\"assembly\":[{}],\"base\":[{}]", steps.join(","), base.join(",")))
}

/// Assembly certificate: d small integers per node instead of a matrix.
fn assembly_certificate(t: &Truss) -> Result<String, String> {
    let a = assembly_json(t, false)
        .or_else(|| assembly_json(t, true))
        .ok_or("no assembly sequence found")?;
    let elems: Vec<String> = t.elements.iter().map(|&(u, v)| format!("{{\"u\":{u},\"v\":{v}}}")).collect();
    Ok(format!(
        "{{\"kind\":\"truss-stability\",\"dim\":{},\"coords\":{},\"elements\":[{}],\"supports\":{}{}}}",
        t.coords[0].len(),
        matrix(&t.coords),
        elems.join(","),
        supports_json(t),
        a
    ))
}

/// Exact M = L diag(D) L^T (L unit lower triangular); errors unless M is positive definite.
fn ldl(m: &[Vec<Rat>]) -> Result<(Mat, Vec<Rat>), String> {
    let n = m.len();
    let mut l: Mat = (0..n).map(|i| (0..n).map(|j| Rat::int((i == j) as i128)).collect()).collect();
    let mut dv = vec![Rat::int(0); n];
    for j in 0..n {
        let mut dj = m[j][j];
        for k in 0..j {
            dj = dj - l[j][k] * l[j][k] * dv[k];
        }
        if dj.num <= 0 {
            return Err("not positive definite".into());
        }
        dv[j] = dj;
        for i in j + 1..n {
            let mut x = m[i][j];
            for k in 0..j {
                x = x - l[i][k] * l[j][k] * dv[k];
            }
            l[i][j] = x / dj;
        }
    }
    Ok((l, dv))
}

/// Lyapunov certificate: A^T P A - P = -I, eps = 1/2, rho = 1 - 1/(2 trace P).
fn lyapunov_certificate(a: &[Vec<Rat>]) -> Result<String, String> {
    let n = a.len();
    let size = n * n;
    let mut m = vec![vec![Rat::int(0); size]; size];
    let mut rhs = vec![Rat::int(0); size];
    for i in 0..n {
        for j in 0..n {
            let row = i * n + j;
            for k in 0..n {
                for l in 0..n {
                    m[row][k * n + l] = m[row][k * n + l] + a[k][i] * a[l][j];
                }
            }
            m[row][row] = m[row][row] - Rat::int(1);
            rhs[row] = Rat::int(if i == j { -1 } else { 0 });
        }
    }
    let minv = inverse(&m)?;
    let mut p = vec![vec![Rat::int(0); n]; n];
    for i in 0..n {
        for j in 0..n {
            for c in 0..size {
                p[i][j] = p[i][j] + minv[i * n + j][c] * rhs[c];
            }
        }
    }
    let tr = (0..n).fold(Rat::int(0), |acc, i| acc + p[i][i]);
    let eps = Rat::new(1, 2);
    let rho = Rat::int(1) - Rat::int(1) / (Rat::int(2) * tr);
    let atpa = matmul(&matmul(&transpose(a), &p), a);
    let m1: Mat = (0..n).map(|i| (0..n).map(|j| p[i][j] - if i == j { eps } else { Rat::int(0) }).collect()).collect();
    let m2: Mat = (0..n).map(|i| (0..n).map(|j| rho * p[i][j] - atpa[i][j]).collect()).collect();
    let (l1, d1) = ldl(&m1)?;
    let (l2, d2) = ldl(&m2)?;
    Ok(format!(
        "{{\"kind\":\"dlti-lyapunov\",\"A\":{},\"P\":{},\"epsilon\":{},\"rho\":{},\"L1\":{},\"D1\":{},\"L2\":{},\"D2\":{}}}",
        matrix(a),
        matrix(&p),
        eps.json(),
        rho.json(),
        matrix(&l1),
        vector(&d1),
        matrix(&l2),
        vector(&d2)
    ))
}

/// Closed loop A - B K of the sampled double integrator (h = 1, K = (1/4, 7/8)).
fn double_integrator_closed_loop() -> Mat {
    let (h, k1, k2) = (Rat::int(1), Rat::new(1, 4), Rat::new(7, 8));
    let (b0, b1) = (h * h / Rat::int(2), h);
    vec![vec![Rat::int(1) - b0 * k1, h - b0 * k2], vec![Rat::int(0) - b1 * k1, Rat::int(1) - b1 * k2]]
}

fn check(root: &str, files: &[&str]) -> i32 {
    Command::new(format!("{root}/scripts/engfacts-check"))
        .args(files)
        .status()
        .map(|s| s.code().unwrap_or(-1))
        .unwrap_or(-1)
}

fn main() {
    let panels: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(4);
    let root = std::env::var("ENGFACTS_HOME").unwrap_or_else(|_| "../..".into());
    let t = warren(panels, -10);
    let (mut q, r) = solve(&t).unwrap_or_else(|e| {
        eprintln!("solver error: {e}");
        std::process::exit(2)
    });
    std::fs::write("warren_rust.json", certificate(&t, &q, &r)).expect("write certificate");
    q[0] = q[0] + Rat::int(1); // tamper with one force density
    std::fs::write("warren_rust_tampered.json", certificate(&t, &q, &r)).expect("write certificate");
    let produce = || -> Result<(), String> {
        std::fs::write("warren_rust_stability.json", stability_certificate(&t)?).map_err(|e| e.to_string())?;
        std::fs::write("warren_rust_assembly.json", assembly_certificate(&t)?).map_err(|e| e.to_string())?;
        std::fs::write("lyapunov_rust.json", lyapunov_certificate(&double_integrator_closed_loop())?)
            .map_err(|e| e.to_string())
    };
    produce().unwrap_or_else(|e| {
        eprintln!("producer error: {e}");
        std::process::exit(2)
    });
    let ok = check(
        &root,
        &["warren_rust.json", "warren_rust_stability.json", "warren_rust_assembly.json", "lyapunov_rust.json"],
    ) == 0
        && check(&root, &["warren_rust_tampered.json"]) == 1;
    println!(
        "{}",
        if ok {
            "as expected: equilibrium, stability (inverse and assembly) and Lyapunov certificates verified, tampered rejected"
        } else {
            "UNEXPECTED checker result"
        }
    );
    std::process::exit(if ok { 0 } else { 1 });
}
