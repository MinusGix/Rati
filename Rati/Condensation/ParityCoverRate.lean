/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LetterCover
import Rati.Condensation.ParityHistory

/-!
# One explicit parity code bound for all tasks at once
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

theorem minimum_cell (x : Bool × Bool) : n.p ≤ 2 * (square n).p x := by
  change n.p ≤ 2 * cell n x.1 x.2
  unfold cell
  split <;> linarith only [n.small]

/-- The very same code provides every requested tolerance satisfying
the explicit inequality. The other simulation is always exact. -/
theorem quantitative_cover (k : ℕ) [NeZero k] :
    ∃ s : (Fin k → Triple) → Fin k → Bool,
      objective ((triple n).iid k) (fun i => words k read i ∘ Law.word k source) s ≤
        k * binaryRate n.p + Law.overhead 8 2 k ∧
      (((triple_push n).iid k).withIndex s).BlackwellDominates (bitChannel n) ∧
      ∀ {ε : ℝ}, 0 ≤ ε → Law.overhead 8 2 k ≤ k * (n.p * ε ^ 2) →
        (bitChannel n).Simulates (((triple_push n).iid k).withIndex s) ε := by
  obtain ⟨s,c⟩ := (triple n).letter_cover source label k
  have b := c.price (y := fun i => read i ∘ source)
  have a : Fintype.card Triple = 8 := by decide
  rw [triple_cost,a,Fintype.card_bool] at b
  refine ⟨s,b,c.recover (u := id) (triple_push n),fun {_} e h => ?_⟩
  apply c.simulate (u := id) (triple_push n) e
  intro i
  rw [a,Fintype.card_bool]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (minimum_cell n i) (sq_nonneg _)) (Nat.cast_nonneg _))

end Rati.Condensation.NoisyParity.Words
