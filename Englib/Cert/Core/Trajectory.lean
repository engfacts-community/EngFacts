/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Robust
import Englib.Core.ODEPath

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
  "low": [{}], "high": [null], "coordinates": {"P": [[{}]], "Q": [[{}]]} }
```

In each equation, inputs `0, …, n − 1` are the state values (in the order of `state`), input `n` is
the time, and inputs `n + 1, …` are the parameters. `low` and `high` (optional, `null` for no
limit) bound each state value at every time.

On each step the checker works out, with exact fractions: how far the line is from solving the
equations (the *defect*), how fast errors can grow within `radius` of the line (a *rate*, from
slope ranges; below 0 when the system damps errors), and from these the Grönwall bound on the
distance of the true solution. The distance at the end of a step is the start distance of the next.

Errors are measured by their largest value. For systems that swing (a spring, a control loop
with overshoot), that measure grows even when the system settles. Give `coordinates` instead:
two matrices with `x = P w` and `w = Q x`, in which the swing becomes a turning. The checker
proves `P Q = I`, rewrites the equations in the new coordinates, and measures errors there as
one length (Pythagoras), which shrinks in a damped swing.

## Main definitions

* `Cert.TrajectoryLit`, `Cert.VerifiedTrajectory`, `Cert.verifyTrajectoryJson`.
* `Cert.errorScale`: errors are rounded up to whole multiples of `1 / errorScale`.

## Main statements

* `Cert.VerifiedTrajectory.holds`: **every true solution stays within the limits at every time**.

## Tags

certificate, JSON, differential equation, trajectory, Grönwall, simulation
-/

open Lean Set

namespace Englib.Cert

/-- New coordinates: two square matrices, rows first, with `P Q = I`. -/
structure CoordLit where
  /-- Turns new coordinates `w` into the state: `x = P w`. -/
  P : Array (Array RatLit)
  /-- Turns the state into new coordinates: `w = Q x`. -/
  Q : Array (Array RatLit)
  deriving FromJson, ToJson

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
  /-- The solver's state at the middle of each step (optional; one fewer than `states`). The path
  is then a parabola through the three states, which follows a curve much better than a line. -/
  midStates : Option (Array (Array RatLit)) := none
  /-- Largest distance (largest component) of the true start from the first state. -/
  startError : RatLit
  /-- Size of the tube around the path where the rate is computed. -/
  radius : RatLit
  /-- Lowest value allowed for each state value (optional, `null` for none). -/
  low : Option (Array (Option RatLit)) := none
  /-- Highest value allowed for each state value (optional, `null` for none). -/
  high : Option (Array (Option RatLit)) := none
  /-- New coordinates for systems that swing (optional): `x = P w` and `w = Q x`. -/
  coordinates : Option CoordLit := none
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

/-- What a verified certificate proves, in one of two modes: without new coordinates, errors are
measured by their largest value (`Englib.Core.ODECheck`); with new coordinates `P`, `Q`, errors are
measured as one length in those coordinates (`Englib.Core.ODECoord`). -/
def TrajGood {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M : ℕ → Fin n → ℚ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) (low high : Fin n → Option ℚ) :
    Option ((Fin n → Fin n → ℚ) × (Fin n → Fin n → ℚ)) → Prop
  | none => ODEPath.TrajOkQ fs params N T Y M δ E Eps Ks R ∧
      ODEPath.LimitsOkQ (fun _ => 1) N Y M E low high
  | some (P, Q) => ODEPath.TrajOkQE fs P Q params N T Y M δ E Eps Ks R ∧
      ODEPath.LimitsOkQ (ODECoord.rowAbs P) N Y M E low high

instance {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M : ℕ → Fin n → ℚ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) (low high : Fin n → Option ℚ)
    (c : Option ((Fin n → Fin n → ℚ) × (Fin n → Fin n → ℚ))) :
    Decidable (TrajGood fs params N T Y M δ E Eps Ks R low high c) := by
  cases c with
  | none => unfold TrajGood; infer_instance
  | some PQ => unfold TrajGood; infer_instance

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
  /-- Middle states of the steps. -/
  M : ℕ → Fin n → ℚ
  /-- Start error, in every state value. -/
  δ : ℚ
  /-- Proved error at each time (largest value, or length in the new coordinates). -/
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
  /-- New coordinates, if any. -/
  coords : Option ((Fin n → Fin n → ℚ) × (Fin n → Fin n → ℚ))
  /-- Largest error of a state value, for messages. -/
  worst : ℚ
  /-- **Proof**: every step passes its checks, and the widened path stays within the limits. -/
  ok : TrajGood fs params N T Y M δ E Eps Ks R low high coords

/-- **Every true solution stays within the limits at every time from the first to the last**, for
parameters in their ranges and a true start within `δ` of the first state in every value. -/
theorem VerifiedTrajectory.holds (V : VerifiedTrajectory) {p : ℕ → ℝ}
    (hp : ODECheck.ParamsIn V.params p) {x : ℝ → Fin V.n → ℝ}
    (hc : ContinuousOn x (Icc (V.T 0 : ℝ) (V.T V.N)))
    (hx : ∀ t ∈ Ico (V.T 0 : ℝ) (V.T V.N),
      HasDerivWithinAt x (ODECheck.field V.fs p t (x t)) (Ici t) t)
    (h0 : ‖x (V.T 0) - ODECheck.toRv (V.Y 0)‖ ≤ V.δ) {t : ℝ}
    (ht : t ∈ Icc (V.T 0 : ℝ) (V.T V.N)) (j : Fin V.n) :
    (∀ l ∈ V.low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ V.high j, x t j ≤ u) := by
  have hok := V.ok
  revert hok
  cases V.coords with
  | none =>
    intro hok
    obtain ⟨h1, h2⟩ := hok
    exact ODEPath.within_limitsQ V.hN h1 h2 hp hc hx h0 ht j
  | some PQ =>
    intro hok
    obtain ⟨h1, h2⟩ := hok
    exact ODEPath.within_limitsQE V.hN h1 h2 hp hc hx h0 ht j

/-- The defect, rate and end error of one step on the parabola through `y0`, `ym`, `y1` (computed,
then proved by `ODEPath.StepOkQ` or, with `euclid`, by `ODEPath.StepOkQE`). -/
def stepNumbers {n : ℕ} (euclid : Bool) (fs : Fin n → Formula) (params : Array (Interval ℚ))
    (names : Array String) (i : ℕ) (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (δ R : ℚ) :
    Except String (ℚ × ℚ × ℚ) := do
  let what (k : Fin n) : String :=
    if euclid then s!"equation {k} in the new coordinates" else s!"equation {names.getD k ""}"
  -- The defect: the miss at the middle of the step plus its slope in time times half a step.
  let mut ε : ℚ := 0
  for k in List.finRange n do
    let f := ODEPath.defF fs a b y0 ym y1 k
    match Formula.enclose (ODEPath.tbox n ⟨(a + b) / 2, (a + b) / 2⟩ params) f,
        Formula.slope (ODEPath.tbox n ⟨a, b⟩ params) n f with
    | some J, some S =>
      ε := max ε (ODECheck.absHi (some J) + ODECheck.absHi (some S) * ((b - a) / 2))
    | _, _ => throw s!"step {i}: {what k} has no range along the path (a divisor range contains {
        ""}0, a square root or a logarithm has a bad range, a table is read outside its points, {
        ""}or an input is missing)"
  ε := roundUp ε
  let bxR := ODECheck.box n (ODEPath.lowQ y0 ym y1 R) (ODEPath.highQ y0 ym y1 R) ⟨a, b⟩ params
  for k in List.finRange n do
    for j in List.finRange n do
      if (Formula.slope bxR j (fs k)).isNone then
        throw s!"step {i}: the slope of {what k} in value {j} has no range within the radius {
          ""}(narrow the radius or the step)"
  -- The rate: the largest, over the equations (can be below 0).
  let rates := (List.finRange n).map fun k =>
    if euclid then ODECoord.rateE fs bxR k else ∑ j, ODECheck.rate fs bxR k j
  let K := roundUp (rates.foldl max (rates.headD 0))
  let εe := if euclid then n * ε else ε
  let e := roundUp (ODECheck.gbUp δ K εe (b - a))
  unless e < R do
    throw s!"step {i}: the error bound grows to {showDecUp e 9}, not below the radius {
      showDec R 9} (defect {showDecUp εe 9}, rate {showDecUp K 6}); use shorter steps, {
      ""}middle states, a more accurate solver, a larger radius{
      if euclid then "" else ", or new coordinates if the system swings"}"
  return (ε, K, e)

/-- Read a square matrix. -/
def readMatrix (name : String) (n : ℕ) (a : Array (Array RatLit)) :
    Except String (Fin n → Fin n → ℚ) := do
  unless a.size = n do throw s!"{name}: expected {n} rows, got {a.size}"
  for row in a, k in [0:n] do checkVector s!"{name}[{k}]" row n
  pure fun i k => entry a i k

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
  if let some ms := c.midStates then
    unless ms.size = N1 - 1 do
      throw s!"midStates: expected {N1 - 1} (one per step), got {ms.size}"
    for row in ms, k in [0:N1 - 1] do checkVector s!"midStates[{k}]" row n
  checkVector "startError" #[c.startError, c.radius] 2
  let fs : Fin n → Formula := fun k => eqs.getD k (.const 0)
  let T : ℕ → ℚ := fun i => (c.times.getD i default).toRat
  let Y : ℕ → Fin n → ℚ := fun i k => entry c.states i k
  -- Without middle states, the middle of the line: the parabola is then the line.
  let M : ℕ → Fin n → ℚ := match c.midStates with
    | some ms => fun i k => entry ms i k
    | none => fun i k => (Y i k + Y (i + 1) k) / 2
  let δ := c.startError.toRat
  let R := c.radius.toRat
  unless 0 ≤ δ do throw "startError: must not be below 0"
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
  -- New coordinates, if any.
  let coords ← match c.coordinates with
    | none => pure none
    | some cl => do
      let P ← readMatrix "coordinates.P" n cl.P
      let Q ← readMatrix "coordinates.Q" n cl.Q
      unless decide (ODECoord.IsInv P Q) do
        throw "coordinates: P times Q is not the identity matrix"
      pure (some (P, Q))
  let euclid := coords.isSome
  -- The system and the states that the steps check, and the start error there.
  let (gs, Yc, Mc, E0) := match coords with
    | none => (fs, Y, M, δ)
    | some (P, Q) => (ODECoord.Gs P Q fs, fun i => ODECoord.mvQ Q (Y i),
        fun i => ODECoord.mvQ Q (M i), ODECoord.allAbs Q * δ)
  -- The proof needs a start error above 0; a larger one is still true.
  let E0 := max (roundUp E0) (1 / errorScale)
  unless E0 < R do throw s!"startError: the start error {showDecUp E0 9} must be below the radius"
  -- Step by step: defect, rate, error.
  let mut E : Array ℚ := #[E0]
  let mut Eps : Array ℚ := #[]
  let mut Ks : Array ℚ := #[]
  for i in [0:N] do
    let (ε, K, e) ← stepNumbers euclid gs params c.state i (T i) (T (i + 1)) (Yc i) (Mc i)
      (Yc (i + 1)) (E.getD i 0) R
    E := E.push e
    Eps := Eps.push ε
    Ks := Ks.push K
  let Ef : ℕ → ℚ := fun i => E.getD i 0
  let Epsf : ℕ → ℚ := fun i => Eps.getD i 0
  let Ksf : ℕ → ℚ := fun i => Ks.getD i 0
  -- How much each state value is widened, per unit of error.
  let factor : Fin n → ℚ := match coords with
    | none => fun _ => 1
    | some (P, _) => ODECoord.rowAbs P
  let worst := (List.finRange n).foldl (fun m k => max m (factor k * E.foldl max 0)) 0
  if hN : 0 < N then
    if hok : TrajGood fs params N T Y M δ Ef Epsf Ksf R low high coords then
      pure ⟨n, fs, params, N, hN, T, Y, M, δ, Ef, Epsf, Ksf, R, low, high, coords, worst, hok⟩
    else
      -- Find the first step and value beyond a limit, for the message.
      for i in [0:N] do
        for k in List.finRange n do
          let w := factor k * ODECheck.stepErr Ef i
          let lo := ODEPath.lowQ (Y i) (M i) (Y (i + 1)) w k
          let hi := ODEPath.highQ (Y i) (M i) (Y (i + 1)) w k
          if let some l := low k then
            unless l ≤ lo do
              throw s!"{c.state.getD k ""} may go down to {showDec lo 6} on step {i} (from {
                showDec (T i) 6} to {showDecUp (T (i + 1)) 6}), below the limit {showDec l 6}"
          if let some u := high k then
            unless hi ≤ u do
              throw s!"{c.state.getD k ""} may go up to {showDecUp hi 6} on step {i} (from {
                showDec (T i) 6} to {showDecUp (T (i + 1)) 6}), above the limit {
                showDecUp u 6}"
      throw "internal: the step checks did not repeat (please report)"
  else throw "times: give at least two times"

/-- Parse a JSON string and `verifyTrajectory` it. -/
def verifyTrajectoryJson (s : String) : Except String VerifiedTrajectory := do
  let j ← Json.parse s
  let c ← fromJson? (α := TrajectoryLit) j
  verifyTrajectory c

end Englib.Cert
