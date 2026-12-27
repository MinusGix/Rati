/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveRows

/-!
# Conditional prices for nested events
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I : Type} [Fintype I] (n : Noise) (x : Axis I) {u v : I → Bool} {w : ℝ}

private theorem blend {a b z t : ℝ} (l : 0 ≤ a) (k : 0 ≤ b) (small : a + b ≤ 1)
    (i : z ∈ Icc (0 : ℝ) 1) (j : t ∈ Icc (0 : ℝ) 1) :
    a*binEntropy z+b*binEntropy t ≤ binEntropy (a*z+b*t) := by
  rcases (add_nonneg l k).eq_or_lt with e|p
  · simp [show a = 0 by linarith only [l,k,e],show b = 0 by linarith only [l,k,e]]
  have d := div_nonneg l p.le
  have f := div_nonneg k p.le
  have m : a/(a+b) + b/(a+b) = 1 := by rw [← add_div,div_self p.ne']
  have h := convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 i j d f m
  have c := strictConcave_binEntropy.concaveOn.2 i j d f m
  have g := strictConcave_binEntropy.concaveOn.2 h (left_mem_Icc.mpr zero_le_one)
    p.le (sub_nonneg.mpr small) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,binEntropy_zero] at c g
  have e (u v : ℝ) : (a+b)*(a/(a+b)*u + b/(a+b)*v) = a*u + b*v := by
    rw [mul_add,← mul_assoc,← mul_assoc (a+b),mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']
  have t := (mul_le_mul_of_nonneg_left c p.le).trans g
  rwa [e,e] at t

private theorem scaled (h : width x u ≤ w) (t : 0 < w) (s : w ≤ 1) (b : Bool) :
    rate x u b * peakH n w + rate x u (!b) * binEntropy (n.p*w) ≤
      w * (conditional n x b).H u := by
  have m : n.p ≤ 1 := by linarith only [n.small]
  have k : (1-n.p)*w ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (sub_nonneg.mpr m) t.le,
    (mul_le_of_le_one_left t.le (sub_le_self _ n.pos.le)).trans s⟩
  have g : n.p*w ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg n.pos.le t.le,
    (mul_le_of_le_one_left t.le m).trans s⟩
  have e := blend (div_nonneg (rate_mem x u b).1 t.le)
    (div_nonneg (rate_mem x u (!b)).1 t.le)
    (by rw [← add_div,total]; exact (div_le_one t).mpr h) k g
  have l (a c : ℝ) : a/w * (c*w) = c*a := by field_simp
  rw [l,l] at e
  rw [Law.H_binary,mass_true]
  have j := mul_le_mul_of_nonneg_left e t.le
  rw [mul_add,← mul_assoc,← mul_assoc w,mul_div_cancel₀ _ t.ne',mul_div_cancel₀ _ t.ne'] at j
  exact j

private theorem high_low (a : 0 ≤ w) (s : w ≤ 1) :
    binEntropy (n.p*w) ≤ peakH n w := by
  have h : 0 ≤ n.p*w := mul_nonneg n.pos.le a
  have k : n.p*w ≤ (1-n.p)*w := mul_le_mul_of_nonneg_right
    (by linarith only [n.small]) a
  rcases le_total ((1-n.p)*w) (1/2) with l|l
  · exact binEntropy_strictMonoOn.monotoneOn ⟨h,by linarith⟩ ⟨h.trans k,by linarith⟩ k
  rw [peakH,← binEntropy_one_sub ((1-n.p)*w)]
  exact binEntropy_strictMonoOn.monotoneOn ⟨h,by linarith⟩ ⟨by linarith,by linarith⟩
    (by linarith only [s])

theorem single_bit (s : width x v ≤ 1) (b : Bool) :
    binEntropy (n.p * width x v) ≤ (conditional n x b).H v := by
  rcases (width_nonneg x v).eq_or_lt with e|p
  · rw [← e,mul_zero,binEntropy_zero]
    exact Law.H_nonneg _ _
  apply le_of_mul_le_mul_left _ p
  have a := scaled n x le_rfl p s b
  have c := mul_le_mul_of_nonneg_left (high_low n p.le s) (rate_mem x v b).1
  linarith only [a,c,congrArg (· * binEntropy (n.p*width x v)) (total x v b)]

/-- In the two opposite conditional distributions, seeing the
whole mark in one and an early subevent in the other still pays
for a proportional share of the larger entropy. -/
theorem both_bits (h : u ≤ v) (s : width x v ≤ 1) (b : Bool) :
    binEntropy (n.p * width x v) + width x u / width x v * peakH n (width x v) ≤
      (conditional n x (!b)).H v + (conditional n x b).H u := by
  rcases (width_nonneg x v).eq_or_lt with e|p
  · rw [← e,mul_zero,binEntropy_zero,div_zero,zero_mul,add_zero]
    exact add_nonneg (Law.H_nonneg _ _) (Law.H_nonneg _ _)
  apply le_of_mul_le_mul_left _ p
  have a := scaled n x (u := v) le_rfl p s (!b)
  rw [Bool.not_not] at a
  have c := scaled n x (width_le x h) p s b
  have d := mul_nonneg (sub_nonneg.mpr (rate_le x h (!b)))
    (sub_nonneg.mpr (high_low n p.le s))
  rw [mul_add,← mul_assoc (width x v),mul_div_cancel₀ _ p.ne']
  linarith only [a,c,d,congrArg (· * binEntropy (n.p*width x v)) (total x v b),
    congrArg (· * peakH n (width x v)) (total x u b)]

end Rati.Condensation.NoisyParity.Masks.Interactive
