/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueReduction
import Rati.Condensation.ParityParallelExact

/-!
# A frequent reply on every tight branch
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local Parallel TwoReader

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J) (f : I → A) (g : A → J → B)

section
variable [Fintype B]

theorem charge_rows (h : J → B) :
    charge n y x h = (rowPrice n y h false + rowPrice n y h true) / 2 := by
  rw [charge_sum,rowPrice,rowPrice,← Finset.sum_add_distrib,Finset.sum_div]
  rfl

/-- The first message selects a row mixture. Every extra branch
contributes a nonnegative amount. -/
theorem branch_price (a : A) :
    (rate x (hit f a) false * rowPrice n y (g a) false +
      rate x (hit f a) true * rowPrice n y (g a) true) / 2 ≤
      (tableCosts n x y (talk f g)).1 := by
  rw [← Local.average x (hit f a) (rowPrice n y (g a)),first_cost]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : f i = a
  · simp [hit,h]
  simpa only [hit,decide_eq_true_eq,h,↓reduceIte] using
    (mul_nonneg (x.marginal.pos i).le (row_nonneg n y (g (f i)) (x.bit i)))

end

/-- A cheap first message leaves *both* bit values possible after
the frequent label. If a reply has no majority, the two row bounds
then force the entire local channel to be as cheap as sending one bit. -/
theorem reply_popular [Finite B] (a : A) (l : width x (miss f a) < 1)
    (cheap : (tableCosts n x y (talk f g)).1 ≤ Priority.left n.p (width x (miss f a)) 1) :
    ∃ b, 1 / 2 ≤ y.marginal.mass (g a) b := by
  let _ := Fintype.ofFinite B
  by_contra! h
  have k (b) := row_floor n y (g a) (fun z => (h z).le) b
  have price := (branch_price n x y f g a).trans cheap
  rw [bit_reply] at price
  unfold width miss at price l
  rw [rate_compl,rate_compl] at price l
  have u : 0 < rate x (hit f a) false := by
    linarith only [l,(rate_mem x (hit f a) true).2]
  have v : 0 < rate x (hit f a) true := by
    linarith only [l,(rate_mem x (hit f a) false).2]
  have c : charge n y x (g a) ≤ binEntropy n.p := by
    rw [charge_rows]
    rcases (k false).eq_or_lt with i|i
    · rw [← i] at price ⊢
      rcases (k true).eq_or_lt with j|j
      · rw [← j]
        linarith
      linarith only [price,mul_lt_mul_of_pos_left j v]
    linarith only [price,mul_lt_mul_of_pos_left i u,mul_le_mul_of_nonneg_left (k true) v.le]
  obtain ⟨b,t⟩ := popular n y x c
  exact (h b).not_ge t

end Rati.Condensation.NoisyParity.Masks.Dialogue
