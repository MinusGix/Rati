/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchJoint
import Rati.LogicalInduction.BranchEndpoint
import Rati.LogicalInduction.BranchSwitches

/-!
# Computable learning without a common wealth bound

The histories with only finitely many true bits have an elementary learner
and a computable safe price rule. Yet an adversary can force any finite
number of mistakes, so no single online market has a uniform capital bound
on the family. `Effective.separation` proves the reverse independence.
-/

namespace Rati.LogicalInduction.Branching.Examples

open Effective Universal Universal.Interval

def finiteOnes : Set Path := {x | ∃ m, ∀ n ≥ m, x n = false}

def alwaysLeft : List Bool → Bool := fun _ => false

/-- The fixed rule misses precisely the true bits. -/
theorem learned : Predictable finiteOnes := by
  refine ⟨alwaysLeft, Computable.const false, ?_⟩
  rintro x ⟨m, done⟩
  refine ⟨m, fun n => ?_⟩
  have sub : (Finset.range n).filter (fun i => drive alwaysLeft x i ≠ x i) ⊆ Finset.range m := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun ge => (Finset.mem_filter.mp hi).2 (done i ge).symm)
  exact (Finset.card_le_card sub).trans_eq (Finset.card_range m)

theorem prices : Readable ℚ finiteOnes := readable_iff.mpr learned.covered

/-- Every possible finite history occurs. The predictor can therefore
be made wrong on an arbitrary initial segment. -/
theorem unbounded : ¬Uniform ℚ finiteOnes := by
  intro h
  obtain ⟨f, d, online, all⟩ := uniform_iff.mp h
  obtain ⟨x, miss⟩ := contrary online
  let y : Path := fun i => if i < d+1 then x i else false
  have member : y ∈ finiteOnes := ⟨d+1, fun _ hi => ite_eq_right hi.not_gt⟩
  have same : Same y x (d+1) := fun _ hi => ite_eq_left hi
  have eq : (Finset.range (d+1)).filter (fun i => f y i ≠ y i) = Finset.range (d+1) := by
    refine Finset.filter_true_of_mem fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    rw [online y x i (same.mono lt.le), same i lt]
    exact miss i
  have cap := all y member (d+1)
  rw [errors, eq, Finset.card_range] at cap
  exact Nat.not_succ_le_self _ cap

/-- An actual price program using a list of hypotheses. Candidate zero
has no true bit. Candidate `k+1` predicts one true bit every `k+1` days. -/
def candidates (k i : ℕ) : Bool :=
  if k = 0 then false else decide (i % k = 0)

def price (v : List Bool) : ℚ := publish ℚ (quoteCode (learn candidates) v) ()

/-- All prefixes of every listed candidate have a capital bound known
before the first observation. -/
theorem budget (k : ℕ) :
    WealthAt (stream ℚ (candidates k)) payoff
      (fun n _ => price (history (candidates k) n)) 0 (12 * 5 ^ k - 1) := by
  have eq : (fun n (_ : Unit) => price (history (candidates k) n)) =
      forecast ℚ (predict candidates) (candidates k) := by
    rw [← learn_drive, ← posted_eq]
    rfl
  rw [eq]
  exact Odds.forecast_wealth (predict_online candidates) (errors_predict candidates k)

/-- For the third row this is a net cap of 299, including traders with
hindsight. Three extra simulated bits improve it to less than 152. -/
theorem tighter :
    WealthAt (stream ℚ (candidates 2)) payoff
      (posted ℚ (codeAhead (learn candidates) 3) (candidates 2)) 0 (4843 / 32) := by
  convert listed_budget (R := ℚ) candidates 3 2 using 1
  norm_num

/-- At a zero-mistake budget every positive slack is enough, but the
limiting value need not be achievable at rational prices. -/
example : (∀ δ > (0 : ℚ), Odds.Finance {Odds.Endpoint.squares} (6 + δ)) ∧
    ¬Odds.Finance {Odds.Endpoint.squares} (6 : ℚ) :=
  ⟨fun _ h => Odds.offline_slack _ h, Odds.Endpoint.squares_not_financed⟩

example (G : ℚ) : Odds.Finance (Odds.turns 2) G ↔ 150 ≤ G := by
  rw [Odds.turns_iff]
  norm_num

#eval (List.range 7).map fun i =>
  let bits := history (candidates 2) i
  (bits, index candidates (candidates 2) i, learn candidates bits, price bits)

end Rati.LogicalInduction.Branching.Examples
