/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchReading
import Rati.LogicalInduction.BranchTarget

/-!
# When no late report distinguishes the possible targets

For an initially informative meter, simply quote the midpoint through
the finite initial stretch. Thereafter the ideal quote on the actual
path produces exactly the same readings as the public midpoints.
-/

namespace Rati.LogicalInduction.Branching.Display.Reading

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {w : R} {δ : ℕ → R} {a : ℕ → ℕ} {s : Set ℕ}
  {M : ℕ → R → R}

/-- A finite run of informative dates leaves a safe completion possible. -/
theorem hides_of_eventually [Archimedean R] (late : ∃ m, ∀ i ≥ m, Blind M i) : Hides M := by
  obtain ⟨m, blind⟩ := late
  let D : Rule R := fun x i => M i (center R x i)
  have obs : Online D := fun x y i h => congrArg (M i) (center_online R _ _ _ h)
  refine ⟨D, obs, fun x => ?_⟩
  let P : Market Unit R := fun i => if i < m then payoff (center R x i) else target R x i
  have eq (i : ℕ) (hi : m ≤ i) : P i = target R x i := ite_eq_right hi.not_gt
  refine ⟨P, ?_, ?_⟩
  · funext i
    rcases lt_or_ge i m with early | after
    · simp only [D, tape, P, early, ↓reduceIte, payoff]
    rw [tape, eq i after]
    exact blind i after x _ (target_error R x i)
  have cost : FiniteCost (fun _ => (0:R)) := ⟨fun _ => le_rfl, 0, by simp⟩
  refine NearOn.safe (m := m) (fun i hi => ?_) cost (target_safe R x)
  rw [eq _ hi]
  exact Within.refl _ _ _ le_rfl

end Rati.LogicalInduction.Branching.Display.Reading
