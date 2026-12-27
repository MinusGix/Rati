/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitFieldTest
import Rati.Condensation.BitGroupWeights

/-!
# Proper subfields give arbitrarily large finite cutoffs
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open IntermediateField Set
variable {p : ℝ} {Q : ℤ[X]}

/-- Two small order-r values whose ratio recovers the bias up to
a fixed positive integer. At least one is outside any proper subfield. -/
theorem outside_field (i : Irreducible Q) (z : aeval p Q = 0)
    (v : p ∈ Ioo (0 : ℝ) 1) (l : IsUnit (eval 0 Q)) (h : ¬IsCoprime Q (derivative Q))
    (r : ℕ) :
    ∃ H : ℤ[X], Q ^ r ∣ derivative H ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, aeval t Q = 0 → aeval t H ∈ Ioo (0 : ℝ) 1) ∧
      aeval p H ∉ repeatField p := by
  obtain ⟨M,m,c⟩ := scale_flat i z r
  obtain ⟨A,a,b⟩ := c X
  obtain ⟨B,d,t⟩ := small_flat i z r M.toNat
  have u : 0 < (M : ℝ) := by exact_mod_cast m
  have y : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have g (x : ℝ) (e : x ∈ Ioo (0 : ℝ) 1) (w : aeval x Q = 0) :
      aeval x B ∈ Ioo (0 : ℝ) 1 ∧ aeval x (A * B) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨b,f⟩ := t x e w
    rw [show (M.toNat : ℝ) = M by exact_mod_cast Int.toNat_of_nonneg m.le] at f
    rw [map_mul,a x w,aeval_X]
    refine ⟨⟨b,(le_mul_of_one_le_left b.le y).trans_lt f⟩,
      mul_pos (mul_pos u e.1) b,?_⟩
    exact (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right u e.2) b).trans f
  by_cases e : aeval p B ∈ repeatField p
  · refine ⟨A * B,?_,fun x v f => (g x v f).2,fun o => ?_⟩
    · rw [derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_left b _) (dvd_mul_of_dvd_right d _)
    apply h
    rw [map_mul,a p z,aeval_X] at o
    have w := (repeatField p).div_mem
      ((repeatField p).div_mem o e) ((repeatField p).intCast_mem M)
    rw [mul_div_cancel_right₀ _ (g p v z).1.1.ne',mul_comm, mul_div_cancel_right₀ _ u.ne'] at w
    exact (repeatField_eq_iff i z l).mp
      (le_antisymm (repeatField_le p) (adjoin_simple_le_iff.mpr w))
  exact ⟨B,d,fun x v f => (g x v f).1,e⟩

/-- The two entries of a binary tag can survive r further inspections
while the tag fails the all-orders test. -/
theorem temporary_pair (i : Irreducible Q) (z : aeval p Q = 0)
    (v : p ∈ Ioo (0 : ℝ) 1) (l : IsUnit (eval 0 Q)) (h : ¬ IsCoprime Q (derivative Q))
    (r : ℕ) :
    ∃ y ∈ Ioo (0 : ℝ) 1, OrderValue Q p r y ∧ OrderValue Q p r (1-y) ∧
      ¬∀ k, OrderValue Q p k y := by
  obtain ⟨H,d,b,a⟩ := outside_field i z v l h r
  refine ⟨_,b p v z,⟨H,rfl,d,fun _ x t g => (b x t g).1⟩,⟨1-H,?_,?_,?_⟩,fun c => ?_⟩
  · rw [map_sub,map_one]
  · rw [map_sub,derivative_one,zero_sub]
    exact dvd_neg.mpr d
  · intro _ x t g
    rw [map_sub,map_one]
    exact sub_pos.mpr (b x t g).2
  exact a (((repeat_iff_field i z l).mp ((repeat_value_iff i z l).mpr c)).2)

end Rati.Condensation.Law.BitPoly
