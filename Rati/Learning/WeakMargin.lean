/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeakMean

/-! # Removing a random margin from a mean error bound

A bounded discrepancy must vanish in mean if its product with a
nonnegative margin does, provided the margin has a weak limit
without an atom at zero. No independence or density is needed.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι}
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Ω' : Type*} [MeasurableSpace Ω']
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {X : (i : ι) → Ω i → E} {Z : Ω' → E} {g : E → ℝ} {C : ℝ}

/-- The report g controls the error U through an integrable upper
bound B. Only the limiting law needs to exclude the zero set of g. -/
theorem weak_margin {U B : (i : ι) → Ω i → ℝ}
    (h : TendstoInDistribution X L Z P Q) (hg : Continuous g)
    (hp : ∀ᵐ ω ∂Q, 0 < g (Z ω))
    (hu : ∀ᶠ i in L, Integrable (U i) (P i) ∧ Integrable (B i) (P i) ∧
      ∀ ω, U i ω ∈ Icc 0 C ∧ |g (X i ω)| * U i ω ≤ B i ω)
    (hb : Tendsto (fun i => ∫ ω, B i ω ∂P i) L (𝓝 0)) :
    Tendsto (fun i => ∫ ω, U i ω ∂P i) L (𝓝 0) := by
  let F := fun (k : ℕ) (x : E) => max 0 (1 - k * |g x|)
  have hF (k) : Continuous (F k) := continuous_const.max
    (continuous_const.sub (continuous_const.mul hg.abs))
  have hn (k x) : 0 ≤ F k x := le_max_left _ _
  have ht (k x) : F k x ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have hd : Tendsto (fun k => ∫ ω, F k (Z ω) ∂Q) atTop (𝓝 0) := by
    rw [← integral_zero Ω' ℝ (μ := Q)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => ((hF k).measurable.comp_aemeasurable h.aemeasurable_limit).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun ω => ?_) ?_
    · rw [Real.norm_of_nonneg (hn _ _)]
      exact ht _ _
    filter_upwards [hp] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
      (abs_pos.mpr hω.ne')).eventually (eventually_ge_atTop 1)] with k hk
    exact (max_eq_left (sub_nonpos.mpr hk)).symm
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b bpos => ?_⟩
  · filter_upwards [hu] with i hi
    exact ha.trans_le (integral_nonneg fun ω => (hi.2.2 ω).1.1)
  obtain ⟨k, hk⟩ := ((hd.const_mul C).eventually
    (gt_mem_nhds (show C * 0 < b by rwa [mul_zero]))).exists
  have hf : Tendsto (fun i => ∫ ω, F k (X i ω) ∂P i) L (𝓝 (∫ ω, F k (Z ω) ∂Q)) := by
    have hdist (x y : E) : dist (F k x) (F k y) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hn k x, hn k y, ht k x, ht k y]
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      h.forall_aemeasurable h.aemeasurable_limit).mp h
      (BoundedContinuousFunction.mkOfBound ⟨F k, hF k⟩ 1 hdist)
  have hl := (hf.const_mul C).add (hb.const_mul (k : ℝ))
  rw [mul_zero, add_zero] at hl
  filter_upwards [hu, hl.eventually (gt_mem_nhds hk)] with i hi hb'
  have hiF : Integrable (fun ω => F k (X i ω)) (P i) := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hF k).measurable.comp_aemeasurable (h.forall_aemeasurable i)).aestronglyMeasurable
      (ae_of_all _ fun _ => ?_)
    rw [Real.norm_of_nonneg (hn _ _)]
    exact ht _ _
  refine lt_of_le_of_lt ?_ hb'
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiF.const_mul C)
    (hi.2.1.const_mul (k : ℝ))]
  refine integral_mono hi.1 ((hiF.const_mul C).add (hi.2.1.const_mul (k : ℝ))) fun ω => ?_
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hi.2.2 ω
  have he : 1 - k * |g (X i ω)| ≤ F k (X i ω) := le_max_right _ _
  have hs := (mul_le_mul_of_nonneg_left he h₀).trans
    (mul_le_mul_of_nonneg_right h₁ (hn _ _))
  change U i ω ≤ C * F k (X i ω) + k * B i ω
  linarith only [hs, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end Rati.Learning
