/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductPrior
import RatiSLT.PriorRadius
import RatiSLT.SignalRecovery

/-! # Feasible signals under an arbitrary finite reward prior

Even a single supported reward of magnitude R fills the entire
signal interval [-R,R] when paired with uniform amplitude.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity DiscountProbe
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}

def jointSignal (w : ℝ × ℝ) := w.1 * w.2

theorem continuous_jointSignal : Continuous jointSignal :=
  continuous_fst.mul continuous_snd

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasureOnCompacts (jointPrior μ) := by
  unfold jointPrior
  infer_instance

def jointRestricted (μ : Measure ℝ) := (jointPrior μ).restrict rewardSquare

theorem unit_support : (volume.restrict unitInterval).support = unitInterval := by
  apply Subset.antisymm (Measure.support_subset_of_isClosed isClosed_Icc
    (ae_restrict_mem measurableSet_Icc))
  have h : Ioo (-1 : ℝ) 1 ⊆ (volume.restrict unitInterval).support := by
    apply Subset.trans _ Measure.interior_inter_support
    simp [unitInterval, interior_Icc, Measure.support_eq_univ]
  simpa only [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] using
    closure_minimal h Measure.isClosed_support

variable [IsFiniteMeasure μ]

theorem joint_support (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (jointRestricted μ).support = (μ.restrict unitInterval).support ×ˢ unitInterval := by
  rw [jointRestricted, jointPrior, rewardSquare, ← Measure.prod_restrict]
  apply Subset.antisymm
  · have hc := (Measure.isClosed_support (μ := μ.restrict unitInterval)).prod
      (show IsClosed unitInterval from isClosed_Icc)
    apply Measure.support_subset_of_isClosed hc
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hc.measurableSet).mpr
    filter_upwards [Measure.support_mem_ae] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ⟨hx, hy⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change y ∈ unitInterval at hy
  rw [← unit_support] at hy
  apply (Measure.mem_support_iff_forall _).mpr
  intro s hs
  obtain ⟨a, ha, b, hb, hab⟩ := mem_nhds_prod_iff.mp hs
  refine lt_of_lt_of_le ?_ (measure_mono hab)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp hx a ha).ne'
    ((Measure.mem_support_iff_forall y).mp hy b hb).ne'

theorem feasible_signals (hμ : μ unitInterval ≠ 0) :
    jointSignal '' (jointRestricted μ).support = Icc (-(priorRadius μ)) (priorRadius μ) := by
  rw [joint_support]
  apply Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    apply abs_le.mp
    change |x * y| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hy)).trans
      ((reward_compact hμ).le_max continuous_abs hx)
  intro v hv
  obtain ⟨x, hx, he⟩ := (reward_compact hμ).attains continuous_abs
  have hvx : |v| ≤ |x| := he.symm ▸ (abs_le.mpr hv : |v| ≤ priorRadius μ)
  by_cases h : x = 0
  · have hv0 : v = 0 := abs_nonpos_iff.mp (by simpa [h] using hvx)
    exact ⟨(x, 0), ⟨hx, by norm_num [unitInterval]⟩, by simp [jointSignal, hv0]⟩
  refine ⟨(x, v / x), ⟨hx, abs_le.mp ?_⟩, mul_div_cancel₀ v h⟩
  change |v / x| ≤ 1
  rw [abs_div, div_le_iff₀ (abs_pos.mpr h), one_mul]
  exact hvx

theorem local_signal_mass (hμ : μ unitInterval ≠ 0) (hu : |u| ≤ priorRadius μ) :
    HasLocalMass (jointPrior μ) rewardSquare jointSignal u := by
  intro r hr
  obtain ⟨w, hw, e⟩ : u ∈ jointSignal '' (jointRestricted μ).support := by
    rw [feasible_signals hμ]
    exact abs_le.mp hu
  let T := {z | |jointSignal z - u| < r}
  have ht : IsOpen T := isOpen_lt (continuous_jointSignal.sub continuous_const).abs continuous_const
  have hp := (Measure.mem_support_iff_forall w).mp hw T
    (ht.mem_nhds (show |jointSignal w - u| < r by simpa [e] using hr))
  rw [jointRestricted, Measure.restrict_apply ht.measurableSet] at hp
  exact ⟨T ∩ rewardSquare, inter_subset_right,
    ht.measurableSet.inter (measurableSet_Icc.prod measurableSet_Icc), hp, fun _ hx => hx.1.le⟩

end Rati.SLT.ProductModel
