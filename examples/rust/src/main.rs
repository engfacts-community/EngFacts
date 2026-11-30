//! Warren truss: exact rational solve in Rust, EngFacts certificate, Lean check.
//!
//!     cargo run --release -- [PANELS]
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

fn check(root: &str, file: &str) -> i32 {
    Command::new(format!("{root}/scripts/engfacts-check"))
        .arg(file)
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
    let ok = check(&root, "warren_rust.json") == 0 && check(&root, "warren_rust_tampered.json") == 1;
    println!("{}", if ok { "as expected: original verified, tampered rejected" } else { "UNEXPECTED checker result" });
    std::process::exit(if ok { 0 } else { 1 });
}
