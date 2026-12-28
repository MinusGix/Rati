/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeightedOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A mean conditional on selecting a model

Given evidence H in favor of a model and prior odds a against it,
the model receives weight H/(a+H). What is the average loss V among
records selected with this probability?
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V : Ω → ℝ} {a b h k : ℝ}

def share (a h : ℝ) := h / (a + h)

def mean (P : Measure Ω) (H V : Ω → ℝ) (a : ℝ) :=
  weightedMean P V (fun ω => share a (H ω))

theorem share_mem (ha : 0 ≤ a) (hh : 0 < h) : share a h ∈ Ioc (0 : ℝ) 1 :=
  ⟨div_pos hh (by positivity), (div_le_one (by positivity)).mpr (le_add_of_nonneg_left ha)⟩

theorem share_zero (hh : 0 < h) : share 0 h = 1 := by
  rw [share, zero_add, div_self hh.ne']

theorem mean_zero (P : Measure Ω) [IsProbabilityMeasure P] (hH : ∀ ω, 0 < H ω) (V : Ω → ℝ) :
    mean P H V 0 = ∫ ω, V ω ∂P := by
  simp [mean, weightedMean, fun ω => share_zero (hH ω)]

theorem share_order (ha : 0 ≤ a) (hab : a < b) (hh : 0 < h) (hk : 0 < k) (hhk : h < k) :
    share b h * share a k < share a h * share b k := by
  have hb := ha.trans hab.le
  unfold share
  field_simp
  linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hhk)]

theorem share_mono (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hk : 0 < k) (hhk : h ≤ k) :
    share b h * share a k ≤ share a h * share b k := by
  rcases hab.eq_or_lt with rfl | he
  · exact le_rfl
  rcases hhk.eq_or_lt with rfl | hl
  · exact (mul_comm _ _).le
  exact (share_order ha he hh hk hl).le

theorem weight (hm : Measurable H) (hp : ∀ ω, 0 < H ω) (hv : Integrable V P)
    (ha : 0 ≤ a) : MeanWeight P V (fun ω => share a (H ω)) := by
  have hs : Measurable fun ω => share a (H ω) := hm.div (measurable_const.add hm)
  have hn (ω) : ‖share a (H ω)‖ ≤ 1 := by
    obtain ⟨hl, hu⟩ := share_mem ha (hp ω)
    rw [Real.norm_of_nonneg hl.le]
    exact hu
  have hi := (integrable_const (μ := P) (1 : ℝ)).mono'
    hs.aestronglyMeasurable (ae_of_all _ hn)
  refine ⟨hi, hv.norm.mono' (hv.aestronglyMeasurable.mul hs.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hn ω)
  rw [integral_pos_iff_support_of_nonneg (fun ω => (share_mem ha (hp ω)).1.le) hi,
    show Function.support (fun ω => share a (H ω)) = univ from
      eq_univ_of_forall fun ω => (share_mem ha (hp ω)).1.ne', measure_univ]
  exact zero_lt_one

theorem mean_mono (hm : Measurable H) (hp : ∀ ω, 0 < H ω) (hv : Integrable V P)
    (h : ∀ x y, V x < V y → H x ≤ H y) : MonotoneOn (mean P H V) (Ici 0) := by
  intro a ha b hb hab
  refine (weight hm hp hv ha).le (weight hm hp hv hb) (ae_of_all _ fun x => ae_of_all _ fun y => ?_)
  rcases lt_trichotomy (V x) (V y) with hl | he | hl
  · exact mul_nonneg (sub_nonneg.mpr hl.le)
      (sub_nonneg.mpr (share_mono ha hab (hp x) (hp y) (h x y hl)))
  · simp [he]
  refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) (sub_nonpos.mpr ?_)
  rw [mul_comm (share a (H x)), mul_comm (share b (H x))]
  exact share_mono ha hab (hp y) (hp x) (h y x hl)

theorem mean_strict (hm : Measurable H) (hp : ∀ ω, 0 < H ω) (hv : Integrable V P)
    (h : ∀ x y, V x < V y → H x < H y)
    (hn : ∀ᵐ x ∂P, ∀ᵐ y ∂P, V x ≠ V y) : StrictMonoOn (mean P H V) (Ici 0) := by
  intro a ha b hb hab
  refine (weight hm hp hv ha).lt (weight hm hp hv hb) ?_
  filter_upwards [hn] with x hx
  filter_upwards [hx] with y hy
  rcases hy.lt_or_gt with hl | hl
  · exact mul_pos (sub_pos.mpr hl)
      (sub_pos.mpr (share_order ha hab (hp x) (hp y) (h x y hl)))
  refine mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr ?_)
  rw [mul_comm (share a (H x)), mul_comm (share b (H x))]
  exact share_order ha hab (hp y) (hp x) (h y x hl)


theorem mean_continuous (hm : Measurable H) (hp : ∀ ω, 0 < H ω) (hv : Integrable V P) :
    ContinuousOn (mean P H V) (Ici 0) := by
  have hcont (ω : Ω) : ContinuousOn (fun a => share a (H ω)) (Ici 0) := by
    refine continuousOn_const.div (continuousOn_id.add continuousOn_const) fun a ha => ?_
    exact (add_pos_of_nonneg_of_pos ha (hp ω)).ne'
  have hn (a : ℝ) (ha : 0 ≤ a) (ω : Ω) : ‖share a (H ω)‖ ≤ 1 :=
    (Real.norm_of_nonneg (share_mem ha (hp ω)).1.le).trans_le (share_mem ha (hp ω)).2
  have h₁ : ContinuousOn (fun a => ∫ ω, share a (H ω) ∂P) (Ici 0) :=
    continuousOn_of_dominated (fun _ ha => (weight hm hp hv ha).weight.aestronglyMeasurable)
      (fun a ha => ae_of_all _ (hn a ha)) (integrable_const 1) (ae_of_all _ hcont)
  have h₂ : ContinuousOn (fun a => ∫ ω, V ω * share a (H ω) ∂P) (Ici 0) := by
    refine continuousOn_of_dominated (fun _ ha => (weight hm hp hv ha).report.aestronglyMeasurable)
      (fun a ha => ae_of_all _ fun ω => ?_) hv.norm
      (ae_of_all _ fun ω => continuousOn_const.mul (hcont ω))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hn a ha ω)
  exact h₂.div h₁ (fun _ ha => (weight hm hp hv ha).pos.ne')

end Rati.Learning.Selection
