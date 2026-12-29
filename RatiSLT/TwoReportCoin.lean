/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportChoice
import Rati.Learning.BinaryEntropy

/-!
# A private coin of vanishing entropy

To measure M₁ + M₂ ask for agreement, occasionally asking for
the first action instead. The ratio of the two probabilities is
exactly the attenuation. No one needs to tell the receiver which
question they answered.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

def rare (z : ℝ) := |z| / (1 + |z|)

theorem rare_mem (z : ℝ) : rare z ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold rare; positivity,
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)⟩

def switch (z : ℝ) : Question :=
  ⟨fun w => ProbDist.mix (rare z) (rare_mem z).1 (rare_mem z).2
    (ProbDist.dirac (w 0 == w 1)) (ProbDist.dirac (w 0))⟩

theorem rare_entropy (hs : Vanishing (design N d)) :
    Tendsto (fun i => binEntropy (rare (d i))) atTop (𝓝 0) := by
  have hc : Continuous rare :=
    continuous_id.abs.div (continuous_const.add continuous_id.abs) fun z => by
      change 1 + |z| ≠ 0
      positivity
  have ht : Tendsto d atTop (𝓝 0) := hs.limit
  simpa [rare, Function.comp_def] using ((binEntropy_continuous.comp hc).tendsto 0).comp ht

theorem switch_probability {z : ℝ} (hz : 0 < z) (μ : Population) :
    yes (switch z) z μ true =
      1 / 2 + z ^ 2 / (2 * (1 + z)) * (scaledMoment z 1 μ + scaledMoment z 2 μ) := by
  rw [probability, linked_scaled hz.ne', linked_scaled hz.ne']
  norm_num [constant, linear, quadratic, switch, rare, abs_of_pos hz, ProbDist.dirac_apply]
  field_simp
  ring

theorem switch_suffices (hs : Vanishing (design N d)) (he : LinkEnough (design N d) L 2) :
    Estimable (changing L d (switch ∘ d)) combined := by
  have hd : Tendsto d atTop (𝓝 0) := hs.limit
  have ht : Tendsto (fun i => d i ^ 2 / (2 * (1 + d i))) atTop (𝓝 0) := by
    simpa [Pi.div_def] using (hd.pow 2).div ((hd.const_add 1).const_mul 2) (by norm_num)
  have hb : Tendsto (fun i => 3 * d i ^ 2) atTop (𝓝 0) := by
    simpa using (hd.pow 2).const_mul 3
  refine ⟨_, estimate_scaled (L := L) (p := fun i => yes (switch (d i)) (d i))
    (b := fun _ => 1 / 2) ht hb ?_ ?_⟩
  · refine tendsto_atTop_mono' _ ?_
      ((budget_iff.mp he).2.atTop_div_const (by norm_num : (0 : ℝ) < 4 ^ 2))
    filter_upwards [hs.positive, hd.eventually_le_const zero_lt_one] with i hi hi'
    change 0 < d i at hi
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (total_nonneg _) (sq_nonneg _)) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only [hi']) _)
  filter_upwards [hs.positive] with i hi μ
  change 0 < d i at hi
  rw [switch_probability hi, add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity),
    combined, add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  have h₁ := scaled_bias hi 1 μ
  have h₂ := scaled_bias hi 2 μ
  norm_num at h₁ h₂
  linarith only [h₁, h₂]

theorem combined_needs_second (hs : Vanishing (design N d))
    (h : Adaptive L (design N d).individual combined) : LinkEnough (design N d) L 2 := by
  have hn : combined extremes ≠ combined (point zeroSignal) := by
    norm_num [combined, extremes_mean, extremes_second, point_moment, zeroSignal]
  refine (link_available_of_adaptive hs h continuous_combined (by decide : 0 < 2) ?_ hn).2
  intro j hj
  interval_cases j
  · rw [moment_zero, moment_zero]
  simp [extremes_mean, point_moment, zeroSignal]

theorem switch_iff (hs : Vanishing (design N d)) :
    Estimable (changing L d (switch ∘ d)) combined ↔
      Adaptive L (design N d).individual combined := by
  refine ⟨fun h => ?_, fun h => switch_suffices hs (combined_needs_second hs h)⟩
  have he : OneUniform L (design N d).individual combined := ⟨switch ∘ d, h⟩
  exact he.pointwise.adaptive

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
