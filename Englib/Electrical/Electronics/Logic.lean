/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic circuits

## Main definitions

* `Logic.Circuit`: circuit of NAND gates.
* `Logic.Pair`, `Logic.Pair.Check`: do two circuits give the same outputs?
* `Logic.ripple`: adder.

## Main statements

* `Logic.Pair.same`: what the check proves.
* `Logic.ripple_value`: **the adder adds**, for every size.
* `Logic.not_eq`, `and_eq`, `or_eq`: NAND gates make the others.

## Implementation notes

Values only: delays, voltages and manufacturing are not modelled. All inputs are
tried, so the check is slow beyond about 20 inputs.

## Tags

logic, NAND, adder, equivalence
-/

namespace Englib

namespace Logic

/-- NAND gate. -/
def nand (a b : Bool) : Bool := !(a && b)

/-- NOT from NAND. -/
theorem not_eq (a : Bool) : nand a a = !a := by cases a <;> rfl

/-- AND from NAND. -/
theorem and_eq (a b : Bool) : nand (nand a b) (nand a b) = (a && b) := by
  cases a <;> cases b <;> rfl

/-- OR from NAND. -/
theorem or_eq (a b : Bool) : nand (nand a a) (nand b b) = (a || b) := by
  cases a <;> cases b <;> rfl

/-- NAND gates in order. Wires are numbered: first the inputs, then one per gate. -/
structure Circuit where
  /-- The two wires entering each gate. -/
  gates : List (ℕ × ℕ)
  /-- Output wires. -/
  outputs : List ℕ

namespace Circuit

variable (c : Circuit)

/-- Values of all wires, from those already known. A wire that does not exist counts as off;
`Wired` excludes it. -/
def run : List (ℕ × ℕ) → List Bool → List Bool
  | [], w => w
  | g :: l, w => run l (w ++ [nand (w.getD g.1 false) (w.getD g.2 false)])

/-- Every gate reads earlier wires. -/
def GatesWired : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | g :: l, n => g.1 < n ∧ g.2 < n ∧ GatesWired l (n + 1)

/-- Decidability of `GatesWired`. -/
def decGatesWired : (l : List (ℕ × ℕ)) → (n : ℕ) → Decidable (GatesWired l n)
  | [], _ => .isTrue trivial
  | _ :: l, n =>
    have := decGatesWired l (n + 1)
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance decidableGatesWired (l : List (ℕ × ℕ)) (n : ℕ) : Decidable (GatesWired l n) :=
  decGatesWired l n

/-- All gates and outputs read existing wires, for `n` inputs. -/
def Wired (n : ℕ) : Prop :=
  GatesWired c.gates n ∧ ∀ o ∈ c.outputs, o < n + c.gates.length

instance decidableWired (n : ℕ) : Decidable (c.Wired n) := by unfold Wired; infer_instance

/-- Outputs. -/
def eval {n : ℕ} (x : Fin n → Bool) : List Bool :=
  let w := run c.gates (List.ofFn x)
  c.outputs.map fun o => w.getD o false

end Circuit

/-- Two circuits with the same inputs. -/
structure Pair where
  /-- Number of inputs. -/
  inputs : ℕ
  /-- First circuit. -/
  left : Circuit
  /-- Second circuit. -/
  right : Circuit

namespace Pair

variable (p : Pair)

/-- **Exact check**: every input is tried. -/
def Check : Prop :=
  p.left.Wired p.inputs ∧ p.right.Wired p.inputs ∧
    ∀ x : Fin p.inputs → Bool, p.left.eval x = p.right.eval x

instance decidableCheck : Decidable p.Check := by unfold Check; infer_instance

variable {p}

/-- **The circuits give the same outputs for all inputs.** -/
theorem same (h : p.Check) (x : Fin p.inputs → Bool) : p.left.eval x = p.right.eval x := h.2.2 x

end Pair

/-- Sum bit of a full adder. -/
def sumBit (a b c : Bool) : Bool := xor (xor a b) c

/-- Carry bit of a full adder. -/
def carryBit (a b c : Bool) : Bool := (a && b) || (c && (xor a b))

/-- A full adder adds three bits. -/
theorem full (a b c : Bool) :
    (sumBit a b c).toNat + 2 * (carryBit a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Adder of two numbers, lowest bits first, with a carry: the sum bits and the last carry. -/
def ripple : List (Bool × Bool) → Bool → List Bool × Bool
  | [], c => ([], c)
  | d :: l, c =>
    let r := ripple l (carryBit d.1 d.2 c)
    (sumBit d.1 d.2 c :: r.1, r.2)

/-- Number with the given bits, lowest first. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * value l

/-- **The adder adds**, for every size. -/
theorem ripple_value (l : List (Bool × Bool)) (c : Bool) :
    value (ripple l c).1 + 2 ^ l.length * (ripple l c).2.toNat =
      value (l.map Prod.fst) + value (l.map Prod.snd) + c.toNat := by
  induction l generalizing c with
  | nil => simp [ripple, value]
  | cons d l ih =>
    have h := ih (carryBit d.1 d.2 c)
    have f := full d.1 d.2 c
    simp only [ripple, value, List.map_cons, List.length_cons, pow_succ]
    linarith

end Logic

end Englib
