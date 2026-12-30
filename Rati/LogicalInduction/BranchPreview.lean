/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchPreviewLoss
import Rati.LogicalInduction.BranchMaturity

/-!
# The exact price of preview

At date `i` let a pricing rule read the first `i + a i` bits. One rule
succeeds on every history exactly when the residual widths have bounded
total. In the lower bound many dates may see the same prefix. Choose
the latest such date and contradict just that forecast. Its charge
covers the other dates at the same maturity at a cost of at most 4/3.

This is a bound on information available before acting. The loss theorem
in `BranchPreviewLoss` instead uses the same bits to evaluate a past action.
-/

namespace Rati.LogicalInduction.Branching.Preview

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {P : Market Unit R} {M : Rule (Unit → R)} {x : Path} {a : ℕ → ℕ} {i j : ℕ}

/-- One estimator, chosen before the path, with an arbitrary fixed
schedule of preview lengths. -/
def Enough (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : ℕ → ℕ) : Prop :=
  ∃ M : Rule (Unit → R), Sees a M ∧
    ∀ x, IsLogicalInductorStream (stream R x) payoff Set.univ (M x)

/-- Consider the quote with least preview among all those that see the
first `t` bits. Ignore prefix lengths that are never used. -/
private def guess (a : ℕ → ℕ) (M : Rule (Unit → R)) : Rule Bool :=
  fun x t => if latest a t + a (latest a t) = t
    then decide (center R x t ≤ M x (latest a t) ()) else false

omit [IsStrictOrderedRing R] in
private theorem guess_online (limited : Sees a M) : Online (guess a M) := by
  intro x y t pre
  unfold guess
  split
  · next h =>
    rw [center_online R x y t pre, limited x y (latest a t) (by rwa [h])]
  rfl

/-- There is a single path that contradicts a dominant quote at every
used prefix length. -/
theorem path_of_rule (limited : Sees a M) :
    ∃ x : Path, ∀ i, latest a (i + a i) = i →
      (1 / 4 : R) ^ a i ≤ 8 * relative (target R x) (M x) i + (1/2:R)^(i+1) := by
  obtain ⟨x, miss⟩ := contrary (guess_online limited)
  refine ⟨x, fun i last => charge a x i ?_⟩
  have wrong := miss (i + a i)
  rw [guess, ite_eq_left (latest_spec i), last] at wrong
  cases h : x (i + a i) <;> rw [h] at wrong
  · exact of_decide_eq_true (Bool.eq_true_of_not_eq_false wrong)
  exact le_of_not_ge (of_decide_eq_false (Bool.eq_false_of_not_eq_true wrong))

/-- No rule beats the delayed midpoint on the yes/no question of
protecting every path. The safe capital bound may depend on the path. -/
theorem enough_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (a : ℕ → ℕ) :
    Enough R a ↔ FiniteCost (fun i => (1 / 4 : R) ^ a i) := by
  constructor
  · rintro ⟨M, limited, safe⟩
    obtain ⟨x, lower⟩ := path_of_rule limited
    exact cost_of_latest (error_budget (safe x)) lower
  exact fun cost => ⟨label R a, label_sees R a, fun x => (label_iff x a).mpr cost⟩

/-- A forecast target can characterize safety on all paths, using
relative absolute loss, exactly at the same information threshold. -/
theorem supervision_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (a : ℕ → ℕ) :
    (∃ M : Rule (Unit → R), Sees a M ∧ ∀ x P,
      IsLogicalInductorStream (stream R x) payoff Set.univ P ↔ FiniteCost (relative (M x) P)) ↔
      FiniteCost (fun i => (1 / 4 : R) ^ a i) := by
  constructor
  · rintro ⟨M, limited, valid⟩
    apply (enough_iff R a).mp
    refine ⟨M, limited, fun x => (valid x (M x)).mpr ?_⟩
    exact ⟨relative_nn _ _, 0, fun n => by simp [relative]⟩
  exact fun cost => ⟨label R a, label_sees R a, fun x P => loss_iff x P cost⟩

end Rati.LogicalInduction.Branching.Preview
