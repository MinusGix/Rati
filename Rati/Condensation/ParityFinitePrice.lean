/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLogCode
import Rati.Condensation.ParityOrderScale

/-!
# The complete order of the finite cost for the distinguished bit

One exact position costs order 1 + log n above the baseline.
Orders from two to n cost order √(nr). Both bounds are uniform
over arbitrary finite independent private masks.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment

variable (p : Noise) {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ)

/-- The upper bound applies to every garbling. -/
theorem finite_price_of_bit (g : (bitChannel p).BlackwellDominates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ExactCode (square p) read K n r (binaryRate p.p + C * Order.overhead n r) := by
  obtain ⟨L,l,u⟩ := log_of_bit p K g
  obtain ⟨B,_,h⟩ := root_of_bit p K g
  refine ⟨max L B,lt_of_lt_of_le l (le_max_left _ _),fun n r a b => ?_⟩
  have t := (Order.overhead_pos a b).le
  by_cases e : r = 1
  · subst r
    refine ExactCode.mono (v := binaryRate p.p + L * Order.overhead n 1) ?_
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) t)) le_rfl
    simpa only [Order.overhead,↓reduceIte] using u n b
  refine ExactCode.mono (v := binaryRate p.p + B * Order.overhead n r) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) t)) le_rfl
  simpa only [Order.overhead,ite_eq_right e] using h n r a b

/-- Every positive length, with one pair of constants for all orders. -/
theorem exact_finite_price (e : K.decisions = (bitChannel p).decisions) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ExactCode (square p) read K n r (binaryRate p.p + C * Order.overhead n r) ∧
      ∀ {v : ℝ}, ExactCode (square p) read K n r v →
        binaryRate p.p + c * Order.overhead n r ≤ v := by
  obtain ⟨c,w,m,t⟩ := Order.bound_constant p
  obtain ⟨C,u,a⟩ := finite_price_of_bit p K (Channel.decisions_eq.mp e).2
  exact ⟨c,C,w,u,fun n r h b => ⟨a n r h b,fun j => Order.finite_le p m t e j h b⟩⟩

/-- The constants are chosen before both lengths and both mask laws. -/
theorem exact_masks_finite_price (e : K.decisions = (bitChannel p).decisions) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      ExactCodeOn (((square p).iid n).prod_fst (α.prod β))
        (masked (words n read)) K r (binaryRate p.p + C * Order.overhead n r) ∧
      ∀ {v : ℝ}, ExactCodeOn (((square p).iid n).prod_fst (α.prod β))
        (masked (words n read)) K r v →
        binaryRate p.p + c * Order.overhead n r ≤ v := by
  obtain ⟨c,w,m,t⟩ := Order.bound_constant p
  obtain ⟨C,u,a⟩ := finite_price_of_bit p K (Channel.decisions_eq.mp e).2
  exact ⟨c,C,w,u,fun n r h b _ _ _ _ α β =>
    ⟨(a n r h b).masked α β,fun j => Order.finite_le_on p m t e j h b
      (fun _ _ _ l => congrArg Prod.fst l) (info_masked _ _ _ _).le⟩⟩

end Rati.Condensation.NoisyParity.Words
