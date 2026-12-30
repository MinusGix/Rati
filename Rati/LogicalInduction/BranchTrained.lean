/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchProgram
import Rati.LogicalInduction.BranchGuarantee

/-!
# Effective prices with an adjustable wealth guarantee

One computable rule per amount of extra simulation works for every row
of a uniformly computable list. Its bound depends on the row index but
its execution does not receive that index.
-/

namespace Rati.LogicalInduction.Branching.Effective

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x : Path} {S : Set Path} {d : ℕ}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem postedAhead (g : List Bool → Bool) (k : ℕ) :
    posted R (codeAhead g k) = ahead R (drive g) k := by
  funext x n
  simp only [posted, codeAhead, simulated, publish, length_history, continue_history, ahead]
  exact congrArg payoff (center_online R _ _ _ (unpack_same _ _))

theorem listed_budget (E : ℕ → Path) (k i : ℕ) :
    WealthAt (stream R (E i)) payoff (posted R (codeAhead (learn E) k) (E i)) 0
      (6 * (1 + (1/4 : R)^k) * 5^i - 1) := by
  rw [postedAhead, learn_drive]
  exact ahead_wealth (predict_online E) (errors_predict E i) k

/-- One total computable bit predictor, with a common mistake bound. -/
def UniformBits (S : Set Path) : Prop :=
  ∃ (g : List Bool → Bool) (d : ℕ), Computable g ∧
    ∀ x ∈ S, ∀ n, errors (drive g) x n ≤ d

/-- Both demands on the *same* price rule. -/
def UniformReadable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : Set Path) : Prop :=
  ∃ (M : Rule (Unit → R)) (g : List Bool → Bool) (K : R), Online M ∧ Computable g ∧
    ∀ x ∈ S, (∀ n, readPrice M x n = drive g x n) ∧ WealthAt (stream R x) payoff (M x) 0 K

theorem uniform_readable_iff [Archimedean R] : UniformReadable R S ↔ UniformBits S := by
  constructor
  · rintro ⟨M, g, K, _, comp, fits⟩
    obtain ⟨d, hd⟩ := exists_nat_gt (4*K)
    refine ⟨g, d, comp, fun x hx n => ?_⟩
    obtain ⟨read, bound⟩ := fits _ hx
    have cap := mistake_bound bound hd.le n
    rw [Nat.zero_add] at cap
    unfold errors at *
    simpa only [show guess (M x) x = drive g x from funext read] using cap
  rintro ⟨g, d, comp, fits⟩
  refine ⟨posted R (quoteCode g), g, 12 * 5 ^ d - 1, posted_online _, comp, fun x hx => ?_⟩
  rw [posted_eq, read_forecast (drive_online _)]
  exact ⟨fun _ => rfl, forecast_wealth (drive_online g) (fits x hx)⟩

end Rati.LogicalInduction.Branching.Effective
