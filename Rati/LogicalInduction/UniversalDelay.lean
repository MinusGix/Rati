/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDelayPrices
import Rati.LogicalInduction.UniversalDelayObstruction
import Rati.LogicalInduction.UniversalDictionaryLift

/-!
# Individual representation need not suffice for extension

The dictionary learns an exact copy of each claim at some finite date
and supports a safe market of its own. The full language has bounded
payoffs and persistence with factor two, and passes every finite
cancellation test at factor eight. Nevertheless, over the rationals
it has no price of finite depth on even a single date.
-/

namespace Rati.LogicalInduction.Universal.Delayed

open Finset
open Rati.LogicalInduction.Universal.Dyadic (Claim)

noncomputable section

variable {i j n : ℕ} {w : Scenario} {p : Book → ℚ} {x : Claim} {y : Table}

/-- A copy of each claim and the time from which it is exact. -/
def copy : Full → Book
  | .inl b => b
  | .inr t => .inr t

def release : Full → ℕ
  | .inl _ => 0
  | .inr t => t.1 - 2

theorem same (x : Full) (le : release x ≤ i) (hw : w ∈ stream.atDay i) :
    payoff w x = report w (copy x) := by
  cases x with
  | inl => rfl
  | inr t => exact (hw.2 t (Nat.sub_le_iff_le_add.mp le)).symm

/-- The finite support of each portfolio gives a last release date. -/
theorem eventuallySpans : Dictionary.EventuallySpans stream payoff books := by
  intro i q _ _ _
  let f (x : Full) : Portfolio Book ℚ := Finsupp.single (copy x) 1
  refine ⟨max i (q.support.sup release), le_max_left .., Finsupp.linearCombination ℚ f q,
    0, fun w hw => ?_⟩
  rw [zero_add, reduced, Dictionary.value_combination]
  refine value_congr fun x hx => ?_
  unfold f
  rw [value_single, one_mul]
  exact same x ((le_sup (f := release) hx).trans (le_max_right ..)) hw

def reflect (w : Scenario) : Scenario :=
  ⟨w.size, w.data, w.bounded, fun t => 2 * w.truth t - w.seen t⟩

theorem reflected_world (hw : w ∈ stream.atDay i) : reflect w ∈ stream.atDay i := by
  constructor
  · intro t
    change |2 * w.truth t - w.seen t - w.truth t| ≤ 12
    rw [show 2 * w.truth t - w.seen t - w.truth t = -(w.seen t - w.truth t) by ring, abs_neg]
    exact hw.1 t
  intro t active
  change 2 * w.truth t - w.seen t = w.truth t
  rw [hw.2 t active]
  ring

theorem midpoint (w : Scenario) :
    payoff w + payoff (reflect w) = (2 : ℚ) • payoff (exactWorld w.data w.bounded w.size) := by
  funext x
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, two_mul]
  rcases x with (b | t) | t
  · rfl
  · change w.seen t + (2 * w.truth t - w.seen t) = w.truth t + w.truth t
    ring
  rfl

/-- An earlier possibility paired with its reflection averages to a
world that survives every future date. -/
theorem persistsAt : PersistsAt stream payoff 0 2 := by
  intro i _ n _ q b B low high w hw
  have eq := congrArg (fun p => value p q) (midpoint w)
  rw [value_add_left, value_smul_left] at eq
  linarith [low _ (reflected_world hw), high _ (possible w.data w.bounded w.size n)]

theorem cap (i : ℕ) : FiniteUpside (stream.atDay i) payoff Set.univ :=
  finiteUpside_of_initial (fun x => ⟨15, fun _ h => bounded h x⟩) i

theorem safe_books : IsLogicalInductorStream stream (Dictionary.payoff payoff books)
    Set.univ market := by rw [reduced]; exact safe

theorem balanced : Balanced stream payoff 0 8 := by
  have deep (i : ℕ) (_ : 0 ≤ i) :
      Centered (stream.atDay i) (Dictionary.payoff payoff books) (market i) 3 := by
    rw [reduced]
    exact depth i
  have ok := Dictionary.coherent_hedged live (m := 0) (Z := market) (books := books)
    (eval := payoff) (fun i hi => (deep i hi).respects (by norm_num)
      (Within.refl _ _ _ (by norm_num)))
  have test := eventuallySpans.covers (fun i _ => cap i) persistsAt (by norm_num)
    deep (by norm_num)
  norm_num at test
  exact test.balanced ok

theorem never_spans : ¬ Dictionary.Recurrent stream payoff books := by
  intro rep
  exact no_market ((rep.exists_iff live).mpr
    ⟨cap, ⟨0, 2, by norm_num, persistsAt⟩, market, safe_books⟩)

/-- Even on a live stream with uniformly bounded rational payoffs,
being able to read every individual payoff eventually does not suffice
to price them all. No single rational daily quote has finite depth. -/
theorem separation :
    (∀ n, (stream.atDay n).Nonempty) ∧
    (∀ w ∈ stream.atDay 0, ∀ x, |payoff w x| ≤ 15) ∧
    PersistsAt stream payoff 0 2 ∧ Balanced stream payoff 0 8 ∧
    Dictionary.EventuallySpans stream payoff books ∧ ¬ Dictionary.Recurrent stream payoff books ∧
    IsLogicalInductorStream stream (Dictionary.payoff payoff books) Set.univ market ∧
    (∀ i p K, ¬ Centered (stream.atDay i) payoff p K) ∧
    ¬ ∃ P, IsLogicalInductorStream stream payoff Set.univ P :=
  ⟨live, fun _ h => bounded h, persistsAt, balanced, eventuallySpans, never_spans,
    safe_books, no_center, no_market⟩

end
end Rati.LogicalInduction.Universal.Delayed
