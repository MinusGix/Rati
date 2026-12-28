/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionStability

/-! # A cap on the odds against a model

The minimum selection probability is set by the largest permitted
odds against the model. Increasing that cap lowers the best selected
mean continuously, towards the essential infimum of the loss.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V : Ω → ℝ} {a b h k : ℝ}
variable {x v : ℝ}

def floorShare (H : Ω → ℝ) (a : ℝ) (ω : Ω) := share a (H ω)

def lowerMean (P : Measure Ω) (H V : Ω → ℝ) (a : ℝ) :=
  minimum P (floorShare H a) V

theorem share_strict (hh : 0 < h) : StrictAntiOn (fun a => share a h) (Ici 0) := by
  intro a ha b _ hab
  exact div_lt_div_of_pos_left hh (add_pos_of_nonneg_of_pos ha hh)
    (add_lt_add_left hab h)

theorem share_tendsto (h : ℝ) :
    Tendsto (fun a => share a h) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ h tendsto_id)

theorem share_continuous (hh : 0 < h) : ContinuousOn (fun a => share a h) (Ici 0) :=
  continuousOn_const.div (continuousOn_id.add continuousOn_const)
    (fun _ ha => (add_pos_of_nonneg_of_pos ha hh).ne')

structure Model (P : Measure Ω) (H V : Ω → ℝ) : Prop where
  evidence_meas : Measurable H
  evidence_pos : ∀ ω, 0 < H ω
  loss_meas : Measurable V
  loss : Integrable V P

namespace Model

variable (m : Model P H V)
include m

omit [IsProbabilityMeasure P] in
theorem problem (ha : 0 ≤ a) : Problem P (floorShare H a) V :=
  ⟨m.evidence_meas.div (measurable_const.add m.evidence_meas),
    fun _ => share_mem ha (m.evidence_pos _), m.loss_meas, m.loss⟩

theorem zero : lowerMean P H V 0 = ∫ ω, V ω ∂P := by
  have hh := (m.problem (a := 0) le_rfl).optimal_eq
  have he : optimal P (floorShare H 0) V = fun _ => 1 := by
    ext ω
    simp [optimal, cutoff, floorShare, share_zero (m.evidence_pos ω)]
  rw [he] at hh
  simpa only [lowerMean, weightedMean, mul_one, integral_const, probReal_univ,
    one_smul, div_one] using hh.symm

theorem antitone : AntitoneOn (lowerMean P H V) (Ici 0) := fun _ ha _ hb hab =>
  (m.problem hb).mono (m.problem ha)
    fun ω => (share_strict (m.evidence_pos ω)).antitoneOn ha hb hab

theorem strict (hu : ¬ ∀ᵐ ω ∂P, V ω ≤ ∫ ω, V ω ∂P) :
    StrictAntiOn (lowerMean P H V) (Ici 0) := by
  intro a ha b hb hab
  exact (m.problem hb).strict_mono (m.problem ha)
    (fun ω => share_strict (m.evidence_pos ω) ha hb hab)
    (fun hz => hu (hz.mono fun _ hω => hω.trans (m.problem hb).minimum_le_mean))

theorem balance_continuous (x : ℝ) : ContinuousOn
    (fun a => balance P (floorShare H a) V x) (Ici 0) := by
  have hi : Integrable (fun ω => |V ω - x|) P := (m.loss.sub (integrable_const _)).abs
  refine continuousOn_of_dominated (F := fun a ω => residual x (floorShare H a ω) (V ω))
    (fun a ha => ((m.problem ha).integrable_residual x).aestronglyMeasurable)
    (fun a ha => ae_of_all _ fun ω => ?_) hi (ae_of_all _ fun ω => ?_)
  · exact residual_abs (Ioc_subset_Icc_self ((m.problem ha).floor_mem ω)) _ _
  exact fun a ha => tendsto_const_nhds.min
    (tendsto_const_nhds.mul (share_continuous (m.evidence_pos ω) a ha))

theorem continuous : ContinuousOn (lowerMean P H V) (Ici 0) := by
  intro a ha
  exact minimum_limit (m.problem ha) (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono
    fun _ hb => m.problem hb) fun x => m.balance_continuous x a ha

theorem balance_top (x : ℝ) :
    Tendsto (fun a => balance P (floorShare H a) V x) atTop
      (𝓝 (balance P 0 V x)) := by
  have hi : Integrable (fun ω => |V ω - x|) P := (m.loss.sub (integrable_const _)).abs
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => |V ω - x|)
    ((eventually_ge_atTop 0).mono fun _ ha =>
      ((m.problem ha).integrable_residual x).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun _ ha => ae_of_all _ fun ω =>
      residual_abs (Ioc_subset_Icc_self ((m.problem ha).floor_mem ω)) _ _)
    hi (ae_of_all _ fun ω => ?_)
  exact tendsto_const_nhds.min (tendsto_const_nhds.mul (share_tendsto (H ω)))

end Model


theorem balance_zero_neg (hv : Integrable V P) (hl : ¬ ∀ᵐ ω ∂P, x ≤ V ω) :
    balance P 0 V x < 0 := by
  let F := fun ω => residual x 0 (V ω)
  have hi : Integrable F P := by
    refine (hv.sub (integrable_const x)).norm.mono'
      (show AEStronglyMeasurable F P by
        unfold F residual
        fun_prop) (ae_of_all _ fun ω => ?_)
    exact residual_abs (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) _ _
  have hh : F ≤ᵐ[P] 0 := ae_of_all _ fun ω =>
    (min_le_right _ _).trans_eq (mul_zero (V ω - x))
  refine lt_of_le_of_ne (integral_nonpos_of_ae hh) fun he => hl ?_
  have h₀ := (integral_eq_iff_of_ae_le hi (integrable_zero _ _ _) hh).mp
    (he.trans (by simp))
  filter_upwards [h₀] with ω hω
  exact sub_nonneg.mp (hω.symm.trans_le (min_le_left _ _))

theorem Model.top (m : Model P H V) (hv : ∀ ω, v ≤ V ω)
    (hl : ∀ x > v, ¬ ∀ᵐ ω ∂P, x ≤ V ω) :
    Tendsto (lowerMean P H V) atTop (𝓝 v) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with a ha
    exact hx.trans_le ((m.problem ha).bound hv)
  filter_upwards [eventually_ge_atTop 0,
    (m.balance_top y).eventually (gt_mem_nhds (balance_zero_neg m.loss (hl y hy)))] with a ha he
  exact (m.problem ha).minimum_lt.mpr he

end Rati.Learning.Selection
