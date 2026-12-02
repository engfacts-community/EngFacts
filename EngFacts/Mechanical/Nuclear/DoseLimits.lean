/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Compliance
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dose limits of workers and the regulations that set them

The rule is generic. A national regulation enters as data: `DoseRegulation`,
found by country (ISO 3166) and name. All doses are in millisievert (mSv).

## Main definitions

* `Nuclear.Reading`: what "`n` consecutive months" means.
* `Nuclear.DoseRegulation`, `Nuclear.doseRegulations`: limits, with the text of
  each, by country and name.
* `Nuclear.Worker`: doses day by day; `Nuclear.DoseRegulation.rule`.
* `Nuclear.Totals.Check`: an exact check on monthly totals.

## Main statements

* `Nuclear.Totals.compliesGiven`: the check gives compliance except for the
  duty to keep the dose of an unborn child as low as reasonably achievable.
* `Nuclear.DoseRegulation.anyDay_stricter`: the `anyDay` reading is at least as
  strict as the `calendarMonths` reading.

## Implementation notes

France: articles R. 4451-6, R. 4451-7 and R. 4451-8 of the labour code (Code
du travail), in our own words. Source read: code.travail.gouv.fr on 2 December
2026, which shows R. 4451-6 and R. 4451-7 as of 1 July 2018 and R. 4451-8 as of
21 August 2021. The transitional lens limit (until 30 June 2023) is not included.

**The text does not say on which day a period of twelve consecutive months
may start.** Both readings are offered; the user names one. With monthly
totals, `anyDay` is checked on one month more, which is sufficient but not
necessary: a refusal does not prove a breach of the law.

Not covered: emergency exposure, radon, classification of workers, zones,
other optimisation duties, workers under sixteen, the public (in France, Code
de la santé publique, R. 1333-11), whether the dosimetry is right, and doses
before the first recorded month. Only recorded doses count. The transcription
has not been reviewed by a lawyer or a radiation protection expert. A country
whose law has another structure needs more fields.

## Tags

nuclear engineering, radiation protection, dose limit, regulation, compliance
-/

namespace EngFacts

namespace Nuclear

/-- First day of each month, counted from the start of the record. -/
structure Calendar where
  /-- First day of month `k`. -/
  start : ℕ → ℕ
  /-- Months follow each other and none is empty. -/
  strictMono : StrictMono start

/-- Readings of "`n` consecutive months". -/
inductive Reading where
  /-- Whole calendar months. -/
  | calendarMonths
  /-- From any day to the same day of the month, `n` months later. -/
  | anyDay
  deriving DecidableEq, Repr

/-- Days `a ≤ i < b` form a period of `n` consecutive months. For `anyDay`,
a day missing in the last month is replaced by the end of that month. -/
def Reading.Period (cal : Calendar) (n : ℕ) : Reading → ℕ → ℕ → Prop
  | calendarMonths, a, b => ∃ k, a = cal.start k ∧ b = cal.start (k + n)
  | anyDay, a, b => ∃ k o, a = cal.start k + o ∧ a < cal.start (k + 1) ∧
      b = min (cal.start (k + n) + o) (cal.start (k + (n + 1)))

/-- Months that certainly contain such a period. -/
def Reading.span (n : ℕ) : Reading → ℕ
  | calendarMonths => n
  | anyDay => n + 1

/-- Every period lies within `span` whole months. -/
theorem Reading.Period.covered {cal : Calendar} {n : ℕ} {r : Reading} {a b : ℕ}
    (h : r.Period cal n a b) :
    ∃ k, cal.start k ≤ a ∧ b ≤ cal.start (k + r.span n) := by
  cases r with
  | calendarMonths => obtain ⟨k, rfl, rfl⟩ := h; exact ⟨k, le_rfl, le_rfl⟩
  | anyDay =>
    obtain ⟨k, o, rfl, -, rfl⟩ := h
    exact ⟨k, Nat.le_add_right _ _, min_le_right _ _⟩

/-- Whole calendar months are also a period in the `anyDay` reading. -/
theorem Reading.Period.anyDay {cal : Calendar} {n a b : ℕ}
    (h : Reading.calendarMonths.Period cal n a b) : Reading.anyDay.Period cal n a b := by
  obtain ⟨k, rfl, rfl⟩ := h
  refine ⟨k, 0, rfl, cal.strictMono (Nat.lt_succ_self k), ?_⟩
  rw [add_zero, min_eq_left (cal.strictMono.monotone (by omega))]

/-- Doses `d`, day by day, never exceed `limit` over `n` consecutive months. -/
def Within (cal : Calendar) (n : ℕ) (r : Reading) (limit : ℚ) (d : ℕ → ℚ) : Prop :=
  ∀ a b, r.Period cal n a b → ∑ i ∈ Finset.Ico a b, d i ≤ limit

/-- `M` bounds the monthly totals of the non-negative daily doses `d`. -/
def BoundedBy (cal : Calendar) (d M : ℕ → ℚ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ ∀ k, ∑ i ∈ Finset.Ico (cal.start k) (cal.start (k + 1)), d i ≤ M k

/-- Totals of consecutive months add up. -/
theorem BoundedBy.sum_le {cal : Calendar} {d M : ℕ → ℚ} (h : BoundedBy cal d M) (k w : ℕ) :
    ∑ i ∈ Finset.Ico (cal.start k) (cal.start (k + w)), d i ≤
      ∑ j ∈ Finset.range w, M (k + j) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive d
      (cal.strictMono.monotone (Nat.le_add_right k w))
      (cal.strictMono.monotone (by omega : k + w ≤ k + (w + 1)))]
    exact add_le_add ih (h.2 (k + w))

/-- **Monthly totals bound every period of `n` consecutive months.** -/
theorem BoundedBy.within {cal : Calendar} {n : ℕ} {r : Reading} {limit : ℚ} {d M : ℕ → ℚ}
    (h : BoundedBy cal d M) (hM : ∀ k, ∑ j ∈ Finset.range (r.span n), M (k + j) ≤ limit) :
    Within cal n r limit d := by
  intro a b hab
  obtain ⟨k, ha, hb⟩ := hab.covered
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha hb)
    fun i _ _ => h.1 i).trans ((h.sum_le k (r.span n)).trans (hM k))

/-- Limits over consecutive months, in mSv. -/
structure DoseLimits where
  /-- Whole body, effective dose. -/
  wholeBody : ℚ
  /-- Extremities, and any 1 cm² of skin (mean), equivalent dose. -/
  skinExtremities : ℚ
  /-- Lens of the eye, equivalent dose. -/
  lens : ℚ

/-- Age groups. -/
inductive AgeGroup where
  /-- Eighteen or more. -/
  | adult
  /-- At least sixteen and under eighteen. -/
  | young
  deriving DecidableEq, Repr

/-- A worker and the doses received day by day. `Area` indexes the surfaces of
1 cm² of skin. -/
structure Worker (Area : Type) where
  /-- Calendar of the record. -/
  calendar : Calendar
  /-- Age group during the whole record. -/
  group : AgeGroup
  /-- Effective dose. -/
  wholeBody : ℕ → ℚ
  /-- Mean equivalent dose of each surface of skin. -/
  skin : Area → ℕ → ℚ
  /-- Equivalent dose of the extremities. -/
  extremities : ℕ → ℚ
  /-- Equivalent dose of the lens of the eye. -/
  lens : ℕ → ℚ
  /-- Equivalent dose of the unborn child, from the declaration of pregnancy to
  birth, if there is one. -/
  unborn : Option ℚ
  /-- That dose is kept as low as reasonably achievable. -/
  UnbornAsLowAsReasonable : Prop

variable {Area : Type}

/-- All doses of the worker are within the limits. -/
def Worker.WithinLimits (n : ℕ) (r : Reading) (L : DoseLimits) (w : Worker Area) : Prop :=
  Within w.calendar n r L.wholeBody w.wholeBody ∧
  (∀ x, Within w.calendar n r L.skinExtremities (w.skin x)) ∧
  Within w.calendar n r L.skinExtremities w.extremities ∧
  Within w.calendar n r L.lens w.lens

/-- Limits, with their text and the workers they cover. -/
structure LimitClause where
  /-- Where the limits are written. -/
  ref : RuleRef
  /-- Age group covered; `none` for every worker. -/
  group : Option AgeGroup
  /-- The limits. -/
  limits : DoseLimits

/-- The clause covers workers of group `g`. -/
def LimitClause.Covers (c : LimitClause) (g : AgeGroup) : Prop := ∀ x ∈ c.group, x = g

instance (c : LimitClause) (g : AgeGroup) : Decidable (c.Covers g) := by
  unfold LimitClause.Covers; infer_instance

/-- Protection of the unborn child: a limit, and a duty to stay low. -/
structure UnbornClause where
  /-- Where the limit is written. -/
  limitRef : RuleRef
  /-- Where the duty is written. -/
  dutyRef : RuleRef
  /-- Limit (mSv) from the declaration of pregnancy to birth. -/
  limit : ℚ
  /-- The dose must be below the limit; otherwise it may also equal it. -/
  strict : Bool

/-- The dose `d` respects the limit. -/
def UnbornClause.OK (u : UnbornClause) (d : ℚ) : Prop :=
  if u.strict then d < u.limit else d ≤ u.limit

instance (u : UnbornClause) (d : ℚ) : Decidable (u.OK d) := by
  unfold UnbornClause.OK; infer_instance

/-- A national regulation of worker doses. -/
structure DoseRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Length of the period of the limits, in months. -/
  months : ℕ
  /-- Limits. -/
  limits : List LimitClause
  /-- Unborn child, if regulated. -/
  unborn : Option UnbornClause

/-- An article of the French labour code. -/
private def labourCode (article edition : String) : RuleRef where
  issuer := "République française"
  identifier := "Code du travail"
  edition := "version shown as of " ++ edition
  clause := article
  jurisdiction := .country .france
  force := .binding

/-- Regulations transcribed so far. France: R. 4451-6 speaks of any worker,
young ones included; R. 4451-8 of those at least sixteen and under eighteen. -/
def doseRegulations : List DoseRegulation := [
  { country := .france
    name := "code-travail-dose-v1"
    months := 12
    limits := [
      ⟨labourCode "R. 4451-6" "2018-07-01", none, ⟨20, 500, 20⟩⟩,
      ⟨labourCode "R. 4451-8" "2021-08-21", some .young, ⟨6, 150, 15⟩⟩]
    unborn := some ⟨labourCode "R. 4451-7, limit" "2018-07-01",
      labourCode "R. 4451-7, as low as reasonably possible" "2018-07-01", 1, true⟩ }]

/-- The regulation of a country with this name. -/
def DoseRegulation.find? (country name : String) : Option DoseRegulation :=
  doseRegulations.find? fun R => R.country.code == country && R.name == name

/-- Requirements on the unborn child. -/
def UnbornClause.requirements (u : UnbornClause) (Area : Type) : List (Requirement (Worker Area)) :=
  [⟨u.limitRef, fun _ => True, fun w => ∀ d ∈ w.unborn, u.OK d⟩,
    ⟨u.dutyRef, fun w => w.unborn.isSome, fun w => w.UnbornAsLowAsReasonable⟩]

/-- **A regulation as a rule**, with a reading of "consecutive months". -/
def DoseRegulation.rule (R : DoseRegulation) (Area : Type) (r : Reading) : Rule (Worker Area) where
  requirements :=
    R.limits.map (fun c =>
      ⟨c.ref, fun w => c.Covers w.group, Worker.WithinLimits R.months r c.limits⟩) ++
    R.unborn.toList.flatMap (UnbornClause.requirements · Area)

/-- The duty that Lean cannot check. -/
def DoseRegulation.evidence (R : DoseRegulation) : List RuleRef :=
  R.unborn.toList.map UnbornClause.dutyRef

/-- A stricter reading keeps limits. -/
theorem Worker.WithinLimits.calendarMonths {n : ℕ} {L : DoseLimits} {w : Worker Area}
    (h : w.WithinLimits n .anyDay L) : w.WithinLimits n .calendarMonths L :=
  ⟨fun a b p => h.1 a b p.anyDay, fun x a b p => h.2.1 x a b p.anyDay,
    fun a b p => h.2.2.1 a b p.anyDay, fun a b p => h.2.2.2 a b p.anyDay⟩

/-- Compliance, clause by clause. -/
theorem DoseRegulation.complies_iff {R : DoseRegulation} {r : Reading} {w : Worker Area} :
    (R.rule Area r).Complies w ↔
      (∀ c ∈ R.limits, c.Covers w.group → w.WithinLimits R.months r c.limits) ∧
      ∀ u ∈ R.unborn, (∀ d ∈ w.unborn, u.OK d) ∧
        (w.unborn.isSome → w.UnbornAsLowAsReasonable) := by
  cases hu : R.unborn <;>
    simp [DoseRegulation.rule, Rule.Complies, UnbornClause.requirements, hu, or_imp, forall_and]

/-- **The `anyDay` reading is at least as strict as `calendarMonths`.** -/
theorem DoseRegulation.anyDay_stricter (R : DoseRegulation) :
    (R.rule Area .anyDay).AtLeastAsStrictAs (R.rule Area .calendarMonths) := by
  intro w h
  rw [DoseRegulation.complies_iff] at h ⊢
  exact ⟨fun c hc hg => (h.1 c hc hg).calendarMonths, h.2⟩

/-- Month `k` of a list of monthly totals; zero after its end. -/
def monthly (l : List ℚ) (k : ℕ) : ℚ := l.getD k 0

/-- Every `span` consecutive months of the list are within the limit. -/
def MonthsOK (n : ℕ) (r : Reading) (limit : ℚ) (l : List ℚ) : Prop :=
  0 ≤ limit ∧ ∀ k < l.length, ∑ j ∈ Finset.range (r.span n), monthly l (k + j) ≤ limit

instance (n : ℕ) (r : Reading) (limit : ℚ) (l : List ℚ) : Decidable (MonthsOK n r limit l) := by
  unfold MonthsOK; infer_instance

/-- Beyond the record every sum is zero. -/
theorem MonthsOK.sum_le {n : ℕ} {r : Reading} {limit : ℚ} {l : List ℚ}
    (h : MonthsOK n r limit l) (k : ℕ) :
    ∑ j ∈ Finset.range (r.span n), monthly l (k + j) ≤ limit := by
  by_cases hk : k < l.length
  · exact h.2 k hk
  · rw [Finset.sum_eq_zero fun j _ => by
      simp [monthly, List.getElem?_eq_none (show l.length ≤ k + j by omega)]]
    exact h.1

/-- Monthly totals of a worker (mSv); `skin` is for the most exposed surface. -/
structure Totals where
  /-- Effective dose. -/
  wholeBody : List ℚ
  /-- Equivalent dose of the most exposed 1 cm² of skin. -/
  skin : List ℚ
  /-- Equivalent dose of the extremities. -/
  extremities : List ℚ
  /-- Equivalent dose of the lens of the eye. -/
  lens : List ℚ
  deriving Repr

/-- The totals bound the doses of the worker: what dosimetry has to establish. -/
def Totals.Bounds (T : Totals) (w : Worker Area) : Prop :=
  BoundedBy w.calendar w.wholeBody (monthly T.wholeBody) ∧
  (∀ x, BoundedBy w.calendar (w.skin x) (monthly T.skin)) ∧
  BoundedBy w.calendar w.extremities (monthly T.extremities) ∧
  BoundedBy w.calendar w.lens (monthly T.lens)

/-- The totals are within the limits. -/
def Totals.Within (T : Totals) (n : ℕ) (r : Reading) (L : DoseLimits) : Prop :=
  MonthsOK n r L.wholeBody T.wholeBody ∧ MonthsOK n r L.skinExtremities T.skin ∧
  MonthsOK n r L.skinExtremities T.extremities ∧ MonthsOK n r L.lens T.lens

instance (T : Totals) (n : ℕ) (r : Reading) (L : DoseLimits) : Decidable (T.Within n r L) := by
  unfold Totals.Within; infer_instance

/-- **Exact check** of monthly totals against a regulation. -/
def Totals.Check (T : Totals) (R : DoseRegulation) (r : Reading) (g : AgeGroup)
    (unborn : Option ℚ) : Prop :=
  (∀ c ∈ R.limits, c.Covers g → T.Within R.months r c.limits) ∧
  ∀ u ∈ R.unborn, ∀ d ∈ unborn, u.OK d

instance (T : Totals) (R : DoseRegulation) (r : Reading) (g : AgeGroup) (u : Option ℚ) :
    Decidable (T.Check R r g u) := by
  unfold Totals.Check; infer_instance

/-- Totals within limits bound the doses. -/
theorem Totals.Within.withinLimits {T : Totals} {n : ℕ} {r : Reading} {L : DoseLimits}
    {w : Worker Area} (h : T.Within n r L) (hT : T.Bounds w) : w.WithinLimits n r L :=
  ⟨hT.1.within h.1.sum_le, fun x => (hT.2.1 x).within h.2.1.sum_le,
    hT.2.2.1.within h.2.2.1.sum_le, hT.2.2.2.within h.2.2.2.sum_le⟩

/-- **The check gives compliance**, except for `R.evidence`, for every worker
whose doses are bounded by the totals. -/
theorem Totals.compliesGiven {T : Totals} {R : DoseRegulation} {r : Reading} {w : Worker Area}
    (h : T.Check R r w.group w.unborn) (hT : T.Bounds w) :
    (R.rule Area r).CompliesGiven R.evidence w := by
  intro q hq he ha
  simp only [DoseRegulation.rule, List.mem_append, List.mem_map, List.mem_flatMap,
    Option.mem_toList] at hq
  rcases hq with ⟨c, hc, rfl⟩ | ⟨u, hu, hq⟩
  · exact (h.1 c hc ha).withinLimits hT
  · simp only [UnbornClause.requirements, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h.2 u hu
    · exact absurd (List.mem_map.mpr ⟨u, Option.mem_toList.mpr hu, rfl⟩) he

/-- Without a pregnancy the check gives compliance. -/
theorem Totals.complies {T : Totals} {R : DoseRegulation} {r : Reading} {w : Worker Area}
    (h : T.Check R r w.group w.unborn) (hT : T.Bounds w) (hu : w.unborn = none) :
    (R.rule Area r).Complies w :=
  DoseRegulation.complies_iff.mpr ⟨fun c hc hg => (h.1 c hc hg).withinLimits hT,
    fun u hR => ⟨h.2 u hR, by simp [hu]⟩⟩

end Nuclear

end EngFacts
