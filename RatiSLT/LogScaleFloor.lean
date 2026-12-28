/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogScale

/-!
# A moment lower bound for finite mixtures of logarithmic scales

For a nonnegative continuous likelihood F, start with a uniform
coordinate x on [-1,1]. Average the likelihood F(exp(t)x) over a
uniform t in [0,T]. This can reduce the posterior k-th moment by at
most a factor k+1, for every even k and any length T.
-/

noncomputable section
namespace Rati.SLT.LogScale

open MeasureTheory Set ScaleIdentity

variable {F : ℝ → ℝ} {T a : ℝ} {k : ℕ}

private theorem expanded_mass (hF : Continuous F) (hf : ∀ u, 0 ≤ F u) (hT : 0 ≤ T) :
    Real.exp (-T) * sectionMass (fun _ => 1) F 0 ≤ sectionMass (fun _ => 1) F T := by
  have hm : MonotoneOn (primitive F) univ :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_univ)
      (continuous_id'.mul (continuous_slice hF)).continuousOn
      (f' := fun x => F x + F (-x))
      (fun x _ => (primitive_deriv hF x).hasDerivWithinAt)
      (fun x _ => add_nonneg (hf _) (hf _))
  have he := hm (mem_univ 1) (mem_univ _) (Real.one_le_exp hT)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  simpa only [primitive, slice, sectionMass, Real.exp_zero, one_mul] using he

theorem total_lower (hF : Continuous F) (hf : ∀ u, 0 ≤ F u) (hT : 0 ≤ T) :
    (1 - Real.exp (-T)) * sectionMass (fun _ => 1) F 0 ≤
      ∫ t in 0..T, sectionMass (fun _ => 1) F t := by
  have hc : Continuous (fun t => Real.exp (-t) * sectionMass (fun _ => 1) F 0) := by fun_prop
  have hi := intervalIntegral.integral_mono_on hT (hc.intervalIntegrable (μ := volume) _ _)
    ((continuous_sectionMass continuous_const hF).intervalIntegrable _ _)
    (fun _ ht => expanded_mass hF hf ht.1)
  rwa [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_neg Real.exp,
    integral_exp, neg_zero, Real.exp_zero] at hi

private theorem expanded_gap (hF : Continuous F) (hf : ∀ u, 0 ≤ F u)
    (hk : Even k) (hT : 0 ≤ T) :
    Real.exp (-T) * (sectionMass (fun _ => 1) F 0 - sectionMass (fun x => x ^ k) F 0) ≤
      sectionMass (fun _ => 1) F T - sectionMass (fun x => x ^ k) F T := by
  let G s := s * (numerator 0 F s - numerator k F s)
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt G (k * numerator k F s) s := by
    have h₀ := numerator_deriv hF (show Even (0 : ℕ) from ⟨0, rfl⟩) hs.ne'
    have h₁ := numerator_deriv hF hk hs.ne'
    convert! (hasDerivAt_id' s).mul (h₀.sub h₁) using 1
    simp only [Pi.sub_apply, Nat.cast_zero, zero_add, one_mul]
    field_simp
    ring
  have hm : MonotoneOn G (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (continuous_id'.mul ((continuous_numerator hF 0).sub
        (continuous_numerator hF k))).continuousOn
      (f' := fun s => k * numerator k F s)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
    exact fun _ _ => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x =>
      mul_nonneg (hk.pow_nonneg x) (hf _))
  have he := hm (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (Real.exp_pos T)) (Real.one_le_exp hT)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  simpa only [G, numerator, sectionMass, Real.exp_zero, pow_zero, one_mul] using he

/-- Any lower bound a for the initial normalized moment yields
a/(k+1) for the mixture, after normalizing the two integrals. -/
theorem mixture_lower (hF : Continuous F) (hf : ∀ u, 0 ≤ F u) (hk : Even k)
    (hT : 0 ≤ T) (ha : a ≤ 1)
    (h : a * sectionMass (fun _ => 1) F 0 ≤ sectionMass (fun x => x ^ k) F 0) :
    a * (∫ t in 0..T, sectionMass (fun _ => 1) F t) ≤
      (k + 1 : ℝ) * ∫ t in 0..T, sectionMass (fun x => x ^ k) F t := by
  have he := finite_identity hF (show Even (0 : ℕ) from ⟨0, rfl⟩) hk T
  simp only [pow_zero, Nat.cast_zero, zero_add, one_mul] at he
  have h₁ := expanded_gap hF hf hk hT
  have h₂ := mul_le_mul_of_nonneg_left (total_lower hF hf hT) (sub_nonneg.mpr ha)
  have h₃ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)))
  linarith only [he, h₁, h₂, h₃]

end Rati.SLT.LogScale
