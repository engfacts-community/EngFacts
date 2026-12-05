/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Robust
import Englib.Core.ODECheck

/-!
# Trajectory certificates (JSON)

A `trajectory` certificate gives the path that a solver computed for a system of differential
equations `x' = F(t, x, p)`, as times and states joined by straight lines. The checker proves that
*every* true solution starting near the first state stays within a computed distance of that path,
for every value of the parameters in their ranges, and that it stays within the limits.

```json
{ "kind": "trajectory", "equations": [{}], "state": ["h"],
  "parameters": [{"name": "k", "lo": {}, "hi": {}}],
  "times": [{}, {}], "states": [[{}], [{}]], "startError": {}, "radius": {},
  "low": [{}], "high": [null] }
```

In each equation, inputs `0, …, n − 1` are the state values (in the order of `state`), input `n` is
the time, and inputs `n + 1, …` are the parameters. `low` and `high` (optional, `null` for no
limit) bound each state value at every time.

On each step the checker works out, with exact fractions: how far the line is from solving the
equations (the *defect*), how fast errors can grow within `radius` of the line (a *rate*, from
slope ranges; below 0 when the system damps errors), and from these the Grönwall bound on the
distance of the true solution. The distance at the end of a step is the start distance of the next.

## Main definitions

* `Cert.TrajectoryLit`, `Cert.VerifiedTrajectory`, `Cert.verifyTrajectoryJson`.
* `Cert.errorScale`: errors are rounded up to whole multiples of `1 / errorScale`.

## Main statements

* `Cert.VerifiedTrajectory.near`: **every true solution stays within the computed distance of the
  solver's path, on every step**.
* `Cert.VerifiedTrajectory.holds`: **every true solution stays within the limits at every time**.

## Tags

certificate, JSON, differential equation, trajectory, Grönwall, simulation
-/

open Lean Set

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TrajectoryLit where
  /-- Must be `"trajectory"`. -/
  kind : String
  /-- The right-hand sides `F`, one formula per state value (JSON trees, as for `robust`). -/
  equations : Array Json
  /-- Names of the state values. -/
  state : Array String
  /-- Parameters and their ranges (optional). -/
  parameters : Option (Array InputLit) := none
  /-- Times, increasing. -/
  times : Array RatLit
  /-- The solver's state at each time. -/
  states : Array (Array RatLit)
  /-- Largest distance (largest component) of the true start from the first state. -/
  startError : RatLit
  /-- Size of the tube around the path where the rate is computed. -/
  radius : RatLit
  /-- Lowest value allowed for each state value (optional, `null` for none). -/
  low : Option (Array (Option RatLit)) := none
  /-- Highest value allowed for each state value (optional, `null` for none). -/
  high : Option (Array (Option RatLit)) := none
  deriving FromJson, ToJson

/-- Errors are rounded up to whole multiples of `1 / errorScale` to keep the fractions short.
Rounding up keeps every bound true; it only adds at most `1 / errorScale` per step. -/
def errorScale : ℕ := 10 ^ 12

/-- `q` rounded up to a whole multiple of `1 / errorScale`. -/
def roundUp (q : ℚ) : ℚ := (Int.ceil (q * (errorScale : ℚ)) : ℚ) / (errorScale : ℚ)

lemma le_roundUp (q : ℚ) : q ≤ roundUp q := by
  unfold roundUp
  have h : (0 : ℚ) < errorScale := by unfold errorScale; positivity
  rw [le_div_iff₀ h]
  exact Int.le_ceil _

/-- A verified trajectory certificate. -/
structure VerifiedTrajectory where
  /-- Number of state values. -/
  n : ℕ
  /-- The right-hand sides. -/
  fs : Fin n → Formula
  /-- Parameter ranges. -/
  params : Array (Interval ℚ)
  /-- Number of steps. -/
  N : ℕ
  /-- There is at least one step. -/
  hN : 0 < N
  /-- Times. -/
  T : ℕ → ℚ
  /-- States. -/
  Y : ℕ → Fin n → ℚ
  /-- Proved distance of the true solution at each time. -/
  E : ℕ → ℚ
  /-- Defect on each step. -/
  Eps : ℕ → ℚ
  /-- Rate on each step (below 0 when the system damps errors). -/
  Ks : ℕ → ℚ
  /-- Tube size. -/
  R : ℚ
  /-- Lowest values allowed. -/
  low : Fin n → Option ℚ
  /-- Highest values allowed. -/
  high : Fin n → Option ℚ
  /-- **Proof**: every step passes its checks. -/
  ok : ODECheck.TrajOk fs params N T Y E Eps Ks R
  /-- **Proof**: the path, widened by the distances, stays within the limits. -/
  lim : ODECheck.LimitsOk N Y E low high

/-- **Every true solution stays within the computed distance of the solver's path, on every step**:
for parameters in their ranges and a true start within `E 0` of the first state, on step `i` the
largest component of the difference is at most the larger of `E i` and `E (i + 1)`. -/
theorem VerifiedTrajectory.near (V : VerifiedTrajectory) {p : ℕ → ℝ}
    (hp : ODECheck.ParamsIn V.params p) {x : ℝ → Fin V.n → ℝ}
    (hc : ContinuousOn x (Icc (V.T 0 : ℝ) (V.T V.N)))
    (hx : ∀ t ∈ Ico (V.T 0 : ℝ) (V.T V.N),
      HasDerivWithinAt x (ODECheck.field V.fs p t (x t)) (Ici t) t)
    (h0 : ‖x (V.T 0) - ODECheck.toRv (V.Y 0)‖ ≤ V.E 0) :
    ∀ i < V.N, ∀ t ∈ Icc (V.T i : ℝ) (V.T (i + 1)),
      ‖x t - ODE.line (ODECheck.toRv (V.Y i))
        (ODECheck.toRv (ODECheck.dir (V.T i) (V.T (i + 1)) (V.Y i) (V.Y (i + 1)))) (V.T i) t‖ ≤
        max (V.E i) (V.E (i + 1)) :=
  ODECheck.traj_bound V.ok hp hc hx h0

/-- **Every true solution stays within the limits at every time from the first to the last.** -/
theorem VerifiedTrajectory.holds (V : VerifiedTrajectory) {p : ℕ → ℝ}
    (hp : ODECheck.ParamsIn V.params p) {x : ℝ → Fin V.n → ℝ}
    (hc : ContinuousOn x (Icc (V.T 0 : ℝ) (V.T V.N)))
    (hx : ∀ t ∈ Ico (V.T 0 : ℝ) (V.T V.N),
      HasDerivWithinAt x (ODECheck.field V.fs p t (x t)) (Ici t) t)
    (h0 : ‖x (V.T 0) - ODECheck.toRv (V.Y 0)‖ ≤ V.E 0) {t : ℝ}
    (ht : t ∈ Icc (V.T 0 : ℝ) (V.T V.N)) (j : Fin V.n) :
    (∀ l ∈ V.low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ V.high j, x t j ≤ u) :=
  ODECheck.within_limits V.hN V.ok V.lim hp hc hx h0 ht j

/-- The defect, rate and end distance of one step (computed, then proved by
`ODECheck.StepOk`). -/
def stepNumbers {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (names : Array String)
    (i : ℕ) (a b : ℚ) (y0 y1 : Fin n → ℚ) (δ R : ℚ) : Except String (ℚ × ℚ × ℚ) := do
  let d := ODECheck.dir a b y0 y1
  let bx0 := ODECheck.box n (ODECheck.lowOf y0 y1 0) (ODECheck.highOf y0 y1 0) ⟨a, b⟩ params
  let mut ε : ℚ := 0
  for k in List.finRange n do
    match Formula.enclose bx0 (fs k) with
    | none => throw s!"step {i}: equation {names.getD k ""} has no range on the step (a divisor {
        ""}range contains 0, a square root or a logarithm has a bad range, a table is read {
        ""}outside its points, or an input is missing)"
    | some J => ε := max ε (max (J.hi - d k) (d k - J.lo))
  ε := roundUp ε
  let bxR := ODECheck.box n (ODECheck.lowOf y0 y1 R) (ODECheck.highOf y0 y1 R) ⟨a, b⟩ params
  -- The rate: the largest, over the equations, of the sum of their rates (can be below 0).
  let mut Kmax : Option ℚ := none
  for k in List.finRange n do
    let mut s : ℚ := 0
    for j in List.finRange n do
      match Formula.slope bxR j (fs k) with
      | none => throw s!"step {i}: the slope of equation {names.getD k ""} in {
          names.getD j ""} has no range within the radius (narrow the radius or the step)"
      | some _ => s := s + ODECheck.rate fs bxR k j
    Kmax := some (match Kmax with | none => s | some m => max m s)
  let K := roundUp (Kmax.getD 0)
  let e := roundUp (ODECheck.gbUp δ K ε (b - a))
  unless e < R do
    throw s!"step {i}: the distance bound grows to {showDecUp e 9}, not below the radius {
      showDec R 9} (defect {showDecUp ε 9}, rate {showDecUp K 6}); use shorter steps, {
      ""}a more accurate solver or a larger radius"
  return (ε, K, e)

/-- Validate a raw `trajectory` certificate. -/
def verifyTrajectory (c : TrajectoryLit) : Except String VerifiedTrajectory := do
  unless c.kind = "trajectory" do throw s!"kind: expected \"trajectory\", got \"{c.kind}\""
  let n := c.state.size
  if n = 0 then throw "state: give at least one state value"
  unless c.equations.size = n do
    throw s!"equations: expected {n} (one per state value), got {c.equations.size}"
  let eqs ← c.equations.mapM parseFormula
  let ps := c.parameters.getD #[]
  for inp in ps, j in [0:ps.size] do
    checkVector s!"parameters[{j}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"parameter {inp.name}: lo is above hi"
  let params : Array (Interval ℚ) := ps.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  let N1 := c.times.size
  if N1 < 2 then throw "times: give at least two times"
  unless c.states.size = N1 do throw s!"states: expected {N1} (one per time), got {c.states.size}"
  checkVector "times" c.times N1
  for row in c.states, k in [0:N1] do checkVector s!"states[{k}]" row n
  checkVector "startError" #[c.startError, c.radius] 2
  let fs : Fin n → Formula := fun k => eqs.getD k (.const 0)
  let T : ℕ → ℚ := fun i => (c.times.getD i default).toRat
  let Y : ℕ → Fin n → ℚ := fun i k => entry c.states i k
  let δ := c.startError.toRat
  let R := c.radius.toRat
  unless 0 ≤ δ do throw "startError: must not be below 0"
  -- The proof needs a start error above 0; a larger one is still true.
  let δ := max δ (1 / errorScale)
  unless δ < R do throw "startError: must be below the radius"
  let N := N1 - 1
  for i in [0:N] do
    unless T i < T (i + 1) do throw s!"times: time {i + 1} is not after time {i}"
  let lim (o : Option (Array (Option RatLit))) (name : String) :
      Except String (Fin n → Option ℚ) := do
    match o with
    | none => pure fun _ => none
    | some a =>
      unless a.size = n do throw s!"{name}: expected {n} entries, got {a.size}"
      if a.any fun v => v.any (·.den == 0) then throw s!"{name}: zero denominator"
      pure fun k => (a.getD k none).map RatLit.toRat
  let low ← lim c.low "low"
  let high ← lim c.high "high"
  -- Step by step: defect, rate, distance.
  let mut E : Array ℚ := #[δ]
  let mut Eps : Array ℚ := #[]
  let mut Ks : Array ℚ := #[]
  for i in [0:N] do
    let (ε, K, e) ← stepNumbers fs params c.state i (T i) (T (i + 1)) (Y i) (Y (i + 1))
      (E.getD i 0) R
    E := E.push e
    Eps := Eps.push ε
    Ks := Ks.push K
  let Ef : ℕ → ℚ := fun i => E.getD i 0
  let Epsf : ℕ → ℚ := fun i => Eps.getD i 0
  let Ksf : ℕ → ℚ := fun i => Ks.getD i 0
  if hN : 0 < N then
    if hok : ODECheck.TrajOk fs params N T Y Ef Epsf Ksf R then
      if hl : ODECheck.LimitsOk N Y Ef low high then
        pure ⟨n, fs, params, N, hN, T, Y, Ef, Epsf, Ksf, R, low, high, hok, hl⟩
      else
        -- Find the first step and value beyond a limit, for the message.
        for i in [0:N] do
          for k in List.finRange n do
            let lo := ODECheck.lowOf (Y i) (Y (i + 1)) (ODECheck.stepErr Ef i) k
            let hi := ODECheck.highOf (Y i) (Y (i + 1)) (ODECheck.stepErr Ef i) k
            if let some l := low k then
              unless l ≤ lo do
                throw s!"{c.state.getD k ""} may go down to {showDec lo 6} on step {i} (from {
                  showDec (T i) 6} to {showDecUp (T (i + 1)) 6}), below the limit {showDec l 6}"
            if let some u := high k then
              unless hi ≤ u do
                throw s!"{c.state.getD k ""} may go up to {showDecUp hi 6} on step {i} (from {
                  showDec (T i) 6} to {showDecUp (T (i + 1)) 6}), above the limit {
                  showDecUp u 6}"
        throw "limits: not met"
    else throw "internal: the step checks did not repeat (please report)"
  else throw "times: give at least two times"

/-- Parse a JSON string and `verifyTrajectory` it. -/
def verifyTrajectoryJson (s : String) : Except String VerifiedTrajectory := do
  let j ← Json.parse s
  let c ← fromJson? (α := TrajectoryLit) j
  verifyTrajectory c

end Englib.Cert
