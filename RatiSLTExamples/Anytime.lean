/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbePath

/-! # Different recommendations along one feedback history

On each exploratory path, eventually every safe price in a
nonempty interval gives opposite decisions under the two priors.
No fixed terminal horizon or deterministic exploration rate is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {H : ProbePlan} {u v c : ℝ} {n : ℕ}

private theorem price_order (hc : 2 < c) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, c * Real.log (Real.log t) / t < b / Real.log t := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero.const_mul c
  simp only [Real.rpow_ofNat, Real.rpow_one, mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hb), eventually_gt_atTop 1] with t ht hg
  have hl := Real.log_pos hg
  have hp := zero_lt_one.trans hg
  rw [← mul_div_assoc, div_lt_iff₀ hp] at ht
  rw [div_lt_div_iff₀ hp hl]
  refine lt_of_le_of_lt ?_ ht
  rw [mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.log_le_self hl.le) hl.le) (zero_le_two.trans hc.le)

theorem anytime_reversal (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (hd : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ c : ℝ, 2 < c → ∀ b ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ n in atTop,
        let t := H.timePath X n ω
        let l := c * Real.log (Real.log t) / t
        let r := b / Real.log t
        l < r ∧ ∀ p ∈ Icc l r, H.directPath X n ω < p ∧ p < H.latentPath X n ω := by
  have hx := follows_fair hiid H
  filter_upwards [hx.ae_expansion hd, hx.ae_direct_upper hd] with ω he hu ht c hc b hb
  filter_upwards [hu ht c hc, (he ht).2.1.eventually (lt_mem_nhds hb.2),
    Filter.Tendsto.eventually ht (price_order hc hb.1)] with n hd' hl hr
  refine ⟨hr, fun p hp => ⟨hd'.trans_le hp.1, hp.2.trans_lt ?_⟩⟩
  have ht' := Real.log_pos (lt_of_lt_of_le (by norm_num) (H.time_ge X n ω))
  rw [div_lt_iff₀ ht', mul_comm]
  exact hl

end Rati.SLT.DiscountProbe.ProbePlan
