/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Means of unbounded reports under convergence in distribution

A uniform bound on a nonnegative continuous moment passes to the
limit. The means of continuous reports growing strictly slower than
this moment converge. Each sample size may use a different data space.
-/

noncomputable section
namespace Rati.Learning
open Filter Set MeasureTheory
open scoped Topology ENNReal

variable {ι : Type*} {L : Filter ι} [L.NeBot]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Ω' : Type*} [MeasurableSpace Ω']
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {X : (i : ι) → Ω i → E} {Z : Ω' → E} {f g : E → ℝ} {C : ℝ}

/-- A moment bound for a tail of the sequence suffices. -/
theorem weak_moment_bound (h : TendstoInDistribution X L Z P Q)
    (hg : Continuous g) (hg' : ∀ x, 0 ≤ g x) (hc : 0 ≤ C)
    (hb : ∀ᶠ i in L, Integrable (fun ω => g (X i ω)) (P i) ∧
      (∫ ω, g (X i ω) ∂P i) ≤ C) :
    Integrable (fun ω => g (Z ω)) Q ∧ (∫ ω, g (Z ω) ∂Q) ≤ C := by
  let F (n : ℕ) (x : E) := min (g x) (n : ℝ)
  have hm (n) : Continuous (F n) := hg.min continuous_const
  have hn (n x) : 0 ≤ F n x := le_min (hg' _) (Nat.cast_nonneg _)
  have hu (n x) : F n x ≤ (n : ℝ) := min_le_right _ _
  have hi (n : ℕ) : Integrable (fun ω => F n (Z ω)) Q := by
    refine (integrable_const (n : ℝ)).mono'
      ((hm n).measurable.comp_aemeasurable h.aemeasurable_limit).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _ _)]
    exact hu _ _
  have hbound (n : ℕ) : (∫ ω, F n (Z ω) ∂Q) ≤ C := by
    have hd (x y) : dist (F n x) (F n y) ≤ (n : ℝ) := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hn n x, hn n y, hu n x, hu n y]
    let φ := BoundedContinuousFunction.mkOfBound ⟨F n, hm n⟩ n hd
    refine le_of_tendsto ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      h.forall_aemeasurable h.aemeasurable_limit).mp h φ) ?_
    filter_upwards [hb] with i hbi
    exact (integral_mono_of_nonneg (f := fun ω => F n (X i ω))
      (ae_of_all _ fun _ => hn _ _) hbi.1 (ae_of_all _ fun _ => min_le_left _ _)).trans hbi.2
  have ht : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (F n (Z ω)) ∂Q) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (g (Z ω)) ∂Q)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => ((hm n).measurable.comp_aemeasurable h.aemeasurable_limit).ennreal_ofReal)
      (ae_of_all _ fun ω i j hij => ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (Nat.cast_le.mpr hij))) (ae_of_all _ fun ω => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (g (Z ω)))] with i hi
    simp only [F, min_eq_left hi]
  have he : (∫⁻ ω, ENNReal.ofReal (g (Z ω)) ∂Q) ≤ ENNReal.ofReal C := by
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (ae_of_all _ fun _ => hn _ _)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hs := (hg.measurable.comp_aemeasurable h.aemeasurable_limit).aestronglyMeasurable
  have hp : 0 ≤ᵐ[Q] (fun ω => g (Z ω)) := ae_of_all _ fun _ => hg' _
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hs hp).mp
    (ne_of_lt (he.trans_lt ENNReal.ofReal_lt_top)), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hs, ← ENNReal.toReal_ofReal hc]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he


omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem clip_report (hf : Continuous f) (hg' : ∀ x, 0 ≤ g x)
    {ε B : ℝ} (he : 0 < ε) (hB : 0 ≤ B)
    (h : ∀ x, |f x| ≤ B ∨ |f x| ≤ ε * g x) :
    ∃ φ : BoundedContinuousFunction E ℝ, ∀ x, |f x - φ x| ≤ ε * g x := by
  let F := fun x => max (-B) (min B (f x))
  have h₁ (x) : -B ≤ F x := le_max_left _ _
  have h₂ (x) : F x ≤ B := max_le (neg_le_self hB) (min_le_left _ _)
  have hd (x y) : dist (F x) (F y) ≤ 2 * B := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [h₁ x, h₂ x, h₁ y, h₂ y]
  refine ⟨BoundedContinuousFunction.mkOfBound
    ⟨F, continuous_const.max (continuous_const.min hf)⟩ _ hd, fun x => ?_⟩
  change |f x - F x| ≤ ε * g x
  have hn := mul_nonneg he.le (hg' x)
  have hu : |f x| ≤ B + ε * g x := (h x).elim
    (fun h => h.trans (le_add_of_nonneg_right hn))
    (fun h => h.trans (le_add_of_nonneg_left hB))
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  rw [abs_le]
  unfold F
  rcases le_total B (f x) with h₃ | h₃
  · rw [min_eq_left h₃, max_eq_right (neg_le_self hB)]
    constructor <;> linarith
  rw [min_eq_right h₃]
  rcases le_total (f x) (-B) with h₄ | h₄
  · rw [max_eq_left h₄]
    constructor <;> linarith
  rw [max_eq_right h₄, sub_self]
  exact ⟨neg_nonpos.mpr hn, hn⟩

private theorem report_error {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Y : α → E} (hy : AEMeasurable Y μ)
    (hf : Continuous f) (hi : Integrable (fun ω => g (Y ω)) μ)
    (hb : (∫ ω, g (Y ω) ∂μ) ≤ C) {ε : ℝ} (he : 0 < ε)
    {φ : BoundedContinuousFunction E ℝ} (hh : ∀ x, |f x - φ x| ≤ ε * g x) :
    Integrable (fun ω => f (Y ω)) μ ∧
      dist (∫ ω, f (Y ω) ∂μ) (∫ ω, φ (Y ω) ∂μ) ≤ ε * C := by
  have hφ : Integrable (fun ω => φ (Y ω)) μ := (integrable_const ‖φ‖).mono'
    (φ.continuous.measurable.comp_aemeasurable hy).aestronglyMeasurable
    (ae_of_all _ fun _ => φ.norm_coe_le_norm _)
  have hh' : ∀ᵐ ω ∂μ, ‖f (Y ω) - φ (Y ω)‖ ≤ ε * g (Y ω) :=
    ae_of_all _ fun _ => hh _
  have hd : Integrable (fun ω => f (Y ω) - φ (Y ω)) μ := (hi.const_mul ε).mono'
    ((hf.sub φ.continuous).measurable.comp_aemeasurable hy).aestronglyMeasurable hh'
  have hfi : Integrable (fun ω => f (Y ω)) μ := by
    simpa only [← Pi.sub_def, sub_add_cancel] using hd.add hφ
  refine ⟨hfi, ?_⟩
  rw [dist_eq_norm, ← integral_sub hfi hφ]
  exact (norm_integral_le_of_norm_le (hi.const_mul ε) hh').trans
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hb he.le))

/-- Reports may be signed. The tail condition holds, for instance,
for any positive power strictly below the controlled absolute moment. -/
theorem weak_mean (h : TendstoInDistribution X L Z P Q)
    (hf : Continuous f) (hg : Continuous g) (hg' : ∀ x, 0 ≤ g x) (hc : 0 ≤ C)
    (hb : ∀ᶠ i in L, Integrable (fun ω => g (X i ω)) (P i) ∧
      (∫ ω, g (X i ω) ∂P i) ≤ C)
    (ht : ∀ ε > 0, ∃ B ≥ 0, ∀ x, |f x| ≤ B ∨ |f x| ≤ ε * g x) :
    Integrable (fun ω => f (Z ω)) Q ∧ Tendsto (fun i => ∫ ω, f (X i ω) ∂P i) L
      (𝓝 (∫ ω, f (Z ω) ∂Q)) := by
  obtain ⟨hi, hu⟩ := weak_moment_bound h hg hg' hc hb
  constructor
  · obtain ⟨B, hB, h₀⟩ := ht 1 zero_lt_one
    obtain ⟨φ, hφ⟩ := clip_report hf hg' zero_lt_one hB h₀
    exact (report_error h.aemeasurable_limit hf hi hu zero_lt_one hφ).1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * C + 1)
  have hp : 0 < δ := by unfold δ; positivity
  have he : δ * (2 * C + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨B, hB, h₀⟩ := ht δ hp
  obtain ⟨φ, hφ⟩ := clip_report hf hg' hp hB h₀
  have hv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h φ
  filter_upwards [hb, Metric.tendsto_nhds.mp hv δ hp] with i hbi hi'
  have h₁ := (report_error (h.forall_aemeasurable i) hf hbi.1 hbi.2 hp hφ).2
  have h₂ := (report_error h.aemeasurable_limit hf hi hu hp hφ).2
  rw [dist_comm] at h₂
  refine lt_of_le_of_lt (dist_triangle4 _ (∫ ω, φ (X i ω) ∂P i) (∫ ω, φ (Z ω) ∂Q) _) ?_
  linarith only [h₁, h₂, hi', he]


theorem weak_mean_sq {Y : (i : ι) → Ω i → ℝ} {U : Ω' → ℝ}
    (h : TendstoInDistribution Y L U P Q) (hc : 0 ≤ C)
    (hb : ∀ᶠ i in L, Integrable (fun ω => (Y i ω) ^ 2) (P i) ∧
      (∫ ω, (Y i ω) ^ 2 ∂P i) ≤ C) :
    Integrable U Q ∧ Tendsto (fun i => ∫ ω, Y i ω ∂P i) L (𝓝 (∫ ω, U ω ∂Q)) := by
  refine weak_mean h continuous_id (continuous_id.pow 2) (fun _ => sq_nonneg _) hc hb ?_
  intro ε hε
  refine ⟨ε⁻¹, by positivity, fun x => or_iff_not_imp_left.mpr fun hx => ?_⟩
  change |x| ≤ ε * x ^ 2
  have he := (inv_lt_iff_one_lt_mul₀ hε).mp (lt_of_not_ge hx)
  rw [← sq_abs, sq, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (by rw [mul_comm ε]; exact he.le)

omit [L.NeBot] in
/-- For a nonnegative continuous report with infinite limiting
expectation, the finite expectations must escape every bounded set. -/
theorem weak_moment_atTop (h : TendstoInDistribution X L Z P Q)
    (hg : Continuous g) (hg' : ∀ x, 0 ≤ g x)
    (hi : ∀ᶠ i in L, Integrable (fun ω => g (X i ω)) (P i))
    (hz : ¬ Integrable (fun ω => g (Z ω)) Q) :
    Tendsto (fun i => ∫ ω, g (X i ω) ∂P i) L atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  by_contra hn
  let s := {i | ¬ B ≤ ∫ ω, g (X i ω) ∂P i}
  let L' := L ⊓ 𝓟 s
  have _ : L'.NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  have h' : TendstoInDistribution X L' Z P Q :=
    ⟨h.forall_aemeasurable, h.aemeasurable_limit, h.tendsto.mono_left inf_le_left⟩
  refine hz (weak_moment_bound h' hg hg' (le_max_left 0 B) ?_).1
  filter_upwards [hi.filter_mono (show L' ≤ L from inf_le_left),
    show ∀ᶠ i in L', i ∈ s from mem_inf_of_right (mem_principal_self s)] with i hi' hs
  exact ⟨hi', (lt_of_not_ge hs).le.trans (le_max_right _ _)⟩

end Rati.Learning
