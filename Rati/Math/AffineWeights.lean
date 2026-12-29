/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Rati.Math.ScalarRecovery
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # Affine recovery with small squared weights

If nearby vectors of measurements force nearby answers, an affine
report works with both small bias and small sensitivity to noise.
The bound on the sum of squared coefficients is independent of the
number of measurements.
-/

public section
namespace Rati.Math.ScalarRecovery
open Set

variable {I Θ : Type*} [Fintype I] {ε : ℝ}

private theorem weights (L : EuclideanSpace ℝ I →L[ℝ] ℝ) (c b : ℝ)
    (x : EuclideanSpace ℝ I) (hε : 0 < ε)
    (h : ∀ y, dist y x ≤ 1 → |L y + c - b| < ε) :
    ∑ i, L (EuclideanSpace.basisFun I ℝ i) ^ 2 ≤ ε ^ 2 := by
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 fun i => L (EuclideanSpace.basisFun I ℝ i)
  have hv : L v = ‖v‖ ^ 2 := by
    conv => lhs; rw [← (EuclideanSpace.basisFun I ℝ).sum_repr v]
    rw [map_sum, EuclideanSpace.real_norm_sq_eq]
    simp only [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr, sq]
    rfl
  change ∑ i, v i ^ 2 ≤ ε ^ 2
  rw [← EuclideanSpace.real_norm_sq_eq]
  refine pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt ?_) _
  intro ht
  have hp := hε.trans ht
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),
      inv_mul_cancel₀ hp.ne']
  have hd : L u = ‖v‖ := by
    unfold u
    rw [map_smul, smul_eq_mul, hv, sq, inv_mul_cancel_left₀ hp.ne']
  have h₁ := (abs_lt.mp (h (x + u) (by simpa [dist_eq_norm] using hu.le))).2
  have h₂ := (abs_lt.mp (h (x - u) (by simpa [dist_eq_norm] using hu.le))).1
  rw [map_add, hd] at h₁
  rw [map_sub, hd] at h₂
  linarith

/-- Squared coefficient budget and uniform absolute bias follow
from separation of all pairs whose answers differ by at least 2ε. -/
theorem small_weights [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    {m : I → Θ → ℝ} {F : Θ → ℝ} (hm : ∀ i, Continuous (m i)) (hf : Continuous F)
    (hc : ∀ x y : Θ, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ∃ z, F z = u * F x + v * F y ∧ ∀ i, m i z = u * m i x + v * m i y)
    (hε : 0 < ε) (h : ∀ x y, (∑ i, (m i x - m i y) ^ 2) ≤ 4 →
      |F x - F y| < 2 * ε) :
    ∃ a : I → ℝ, ∃ c : ℝ, (∑ i, a i ^ 2) ≤ ε ^ 2 ∧
      ∀ x, |(∑ i, a i * m i x) + c - F x| < ε := by
  let M (x : Θ) : EuclideanSpace ℝ I := WithLp.toLp 2 fun i => m i x
  let s := range fun x => (M x, F x)
  have hk : IsCompact s := by
    have hM : Continuous M := (PiLp.continuous_toLp 2 _).comp (continuous_pi hm)
    exact isCompact_range (hM.prodMk hf)
  have hv : Convex ℝ s := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ u v hu hve he
    obtain ⟨z, hz, hz'⟩ := hc x y u v hu hve he
    refine ⟨z, Prod.ext ?_ hz⟩
    ext i
    exact hz' i
  obtain ⟨L, c, hl⟩ := (robust_iff (r := 1) hv hk hε).mpr (by
    rintro _ _ _ _ ⟨x, he⟩ ⟨y, he'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    intro hd
    have hh := pow_le_pow_left₀ dist_nonneg hd 2
    rw [EuclideanSpace.dist_sq_eq] at hh
    simp only [Real.dist_eq, sq_abs] at hh
    exact h x y (hh.trans (by norm_num)))
  inhabit Θ
  refine ⟨_, c, weights L c _ _ hε (hl _ _ ⟨default, rfl⟩), fun x => ?_⟩
  have he : L (M x) = ∑ i, L (EuclideanSpace.basisFun I ℝ i) * m i x := by
    conv => lhs; rw [← (EuclideanSpace.basisFun I ℝ).sum_repr (M x)]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← he]
  exact hl _ _ ⟨x, rfl⟩ _ (by simp)

end Rati.Math.ScalarRecovery
