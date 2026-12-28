/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionMean
import Rati.Learning.WeakMean

/-! # Selection with unbounded evidence

For fixed prior odds, a moment bound on the loss suffices to pass
to a limiting sampling law. As the prior odds against the model grow,
infinite mean evidence can drive the selected mean to infinity.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V : Ω → ℝ} {a b h k : ℝ}

theorem scaled_share_limit (hh : 0 < h) :
    Tendsto (fun a => a * share a h) atTop (𝓝 h) := by
  have ht := (tendsto_const_nhds (x := h)).sub
    ((tendsto_const_nhds (x := h ^ 2)).div_atTop
      (tendsto_atTop_add_const_right _ h tendsto_id))
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  simp only [share, id_eq]
  field_simp
  ring

theorem scaled_mass_top (hm : Measurable H) (hp : ∀ ω, 0 < H ω) (hh : ¬ Integrable H P) :
    Tendsto (fun a => a * ∫ ω, share a (H ω) ∂P) atTop atTop := by
  let Y := fun a ω => a * share a (H ω)
  have hy : TendstoInDistribution Y atTop H (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto
      (fun _ => (measurable_const.mul (hm.div (measurable_const.add hm))).aemeasurable)
      hm.aemeasurable (ae_of_all _ fun ω => scaled_share_limit (hp ω))
  have hi : ∀ᶠ a in atTop, Integrable (fun ω => |Y a ω|) P := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact ((weight hm hp (integrable_const (μ := P) (0 : ℝ)) ha).weight.const_mul _).abs
  have hz : ¬ Integrable (fun ω => |H ω|) P := by
    simp only [fun ω => abs_of_pos (hp ω), hh, not_false_eq_true]
  refine (weak_moment_atTop hy continuous_abs abs_nonneg hi hz).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω =>
    abs_of_nonneg (mul_nonneg ha (share_mem ha (hp ω)).1.le))

theorem mean_top (hm : Measurable H) (hp : ∀ ω, 0 < H ω) (hh : ¬ Integrable H P)
    (hv : Integrable V P) (hv' : ∀ ω, 0 ≤ V ω)
    (hb : ∀ B, ∃ K ≥ 0, ∀ ω, V ω ≤ B → H ω ≤ K) :
    Tendsto (mean P H V) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨K, hK, hk⟩ := hb (2 * B)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (scaled_mass_top hm hp hh).eventually (eventually_ge_atTop (2 * K))]
    with a ha hu
  have h := weight hm hp hv ha.le
  have he (ω : Ω) : (2 * B * a) * share a (H ω) ≤
      a * (V ω * share a (H ω)) + 2 * B * K := by
    have hs := (share_mem ha.le (hp ω)).1
    rcases le_total (V ω) (2 * B) with hl | hl
    · have hk' : a * share a (H ω) ≤ K := by
        rw [share, ← mul_div_assoc, div_le_iff₀ (add_pos ha (hp ω))]
        linarith only [mul_le_mul_of_nonneg_left (hk ω hl) ha.le, mul_nonneg hK (hp ω).le]
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hk' (by positivity)).trans
        (le_add_of_nonneg_left (mul_nonneg ha.le (mul_nonneg (hv' ω) hs.le)))
    have ht := mul_le_mul_of_nonneg_right hl (mul_pos ha hs).le
    linarith only [ht, mul_nonneg hB hK]
  have hc := integral_mono (h.weight.const_mul (2 * B * a))
    ((h.report.const_mul a).add (integrable_const (2 * B * K))) he
  simp only [Pi.add_apply, integral_add (h.report.const_mul a) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hc
  refine (le_max_left b 0).trans ?_
  rw [mean, weightedMean, le_div_iff₀ h.pos, ← mul_le_mul_iff_right₀ ha]
  linarith only [hc, mul_le_mul_of_nonneg_left hu hB]


private theorem extend_share (ha : 0 ≤ a) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 1) ∧ ∀ x > 0, f x = share a x := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨fun _ => 1, continuous_const, fun _ => by simp, fun _ h => (share_zero h).symm⟩
  refine ⟨fun x => share a (max x 0), ?_, fun x => ?_, fun x h => by simp only [max_eq_left h.le]⟩
  · have hh := (continuous_id (X := ℝ)).max (continuous_const (y := 0))
    exact hh.div (continuous_const.add hh)
      (fun _ => (add_pos_of_pos_of_nonneg ha (le_max_right _ _)).ne')
  have h := le_max_right x (0 : ℝ)
  unfold share
  rw [abs_of_nonneg (div_nonneg h (by positivity)), div_le_one (by positivity)]
  exact le_add_of_nonneg_left ha.le

variable {ι : Type*} {L : Filter ι} [L.NeBot] {C : ℝ}
  {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {Q : (i : ι) → Measure (Ω' i)}
  [∀ i, IsProbabilityMeasure (Q i)] {E U : (i : ι) → Ω' i → ℝ}

omit [L.NeBot] in
/-- The posterior mass itself requires no moment hypothesis on the evidence. -/
theorem share_limit (h : TendstoInDistribution E L H Q P) (hp : ∀ ω, 0 < H ω)
    (he : ∀ i ω, 0 < E i ω) (ha : 0 ≤ a) :
    Tendsto (fun i => ∫ ω, share a (E i ω) ∂Q i) L (𝓝 (∫ ω, share a (H ω) ∂P)) := by
  obtain ⟨f, hf, hu, hf'⟩ := extend_share ha
  have hd (x y) : dist (f x) (f y) ≤ 2 := by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hu x, hu y])
  let φ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 2 hd
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h φ
  change Tendsto (fun i => ∫ ω, f (E i ω) ∂Q i) L (𝓝 (∫ ω, f (H ω) ∂P)) at ht
  simpa only [fun ω => hf' _ (hp ω), fun i ω => hf' _ (he i ω)] using ht

/-- Only the loss U needs a uniform moment bound. The evidence E can
have a nonintegrable limiting law. -/
theorem mean_limit (h : TendstoInDistribution (fun i ω => (E i ω, U i ω)) L
    (fun ω => (H ω, V ω)) Q P) (hp : ∀ ω, 0 < H ω) (he : ∀ i ω, 0 < E i ω)
    (hc : 0 ≤ C) (hb : ∀ᶠ i in L, Integrable (fun ω => (U i ω) ^ 2) (Q i) ∧
      (∫ ω, (U i ω) ^ 2 ∂Q i) ≤ C) (ha : 0 ≤ a) :
    Tendsto (fun i => mean (Q i) (E i) (U i) a) L (𝓝 (mean P H V a)) := by
  obtain ⟨f, hf, hu, hf'⟩ := extend_share ha
  have hg : Continuous (fun z : ℝ × ℝ => z.2 ^ 2) := continuous_snd.pow 2
  have hd := weak_mean h (hf.comp continuous_fst) hg (fun _ => sq_nonneg _) hc hb
    (fun _ _ => ⟨1, zero_le_one, fun _ => Or.inl (hu _)⟩)
  have ht (ε : ℝ) (hε : 0 < ε) : ∃ B ≥ 0, ∀ x : ℝ × ℝ,
      |x.2 * f x.1| ≤ B ∨ |x.2 * f x.1| ≤ ε * x.2 ^ 2 := by
    refine ⟨ε⁻¹, by positivity, fun x => ?_⟩
    have hl : |x.2 * f x.1| ≤ |x.2| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
    rcases le_total |x.2| ε⁻¹ with hh | hh
    · exact Or.inl (hl.trans hh)
    refine Or.inr (hl.trans ?_)
    rw [← sq_abs, sq, ← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _)
      ((inv_mul_cancel₀ hε.ne').symm.trans_le
        ((mul_le_mul_of_nonneg_right hh hε.le).trans_eq (mul_comm _ _)))
  have hn := weak_mean h (continuous_snd.mul (hf.comp continuous_fst)) hg
    (fun _ => sq_nonneg _) hc hb ht
  have hl : 0 < ∫ ω, f (H ω) ∂P := by
    have hh (ω) : 0 < f (H ω) := (hf' _ (hp ω)).symm ▸ (share_mem ha (hp ω)).1
    rw [integral_pos_iff_support_of_nonneg (fun ω => (hh ω).le) hd.1,
      show Function.support (fun ω => f (H ω)) = univ from eq_univ_of_forall fun ω => (hh ω).ne',
      measure_univ]
    exact zero_lt_one
  simpa only [Function.comp_apply, Pi.mul_apply, fun ω => hf' _ (hp ω), fun i ω => hf' _ (he i ω),
    Pi.div_def, mean, weightedMean] using hn.2.div hd.2 hl.ne'

end Rati.Learning.Selection
