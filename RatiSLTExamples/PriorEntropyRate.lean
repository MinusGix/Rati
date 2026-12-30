/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PosteriorMismatch
import RatiSLT.SpikePriorKL
import RatiSLT.PosteriorKLMerge
import RatiSLT.LogRateDecay

/-! # Comparing moving priors in relative entropy

For two negative displacements, even the sum of both KL
divergences vanishes exponentially on the square root log
exposure scale. Only the common slab and the weights enter.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

def switchPrior (P : ℕ → unitInterval) (n : ℕ) :=
  equalMeanPrior (P n) uniformWeight 0

def priorKL (P Q : ℕ → unitInterval) (n : ℕ) :=
  (InformationTheory.klDiv (switchPrior P n : Measure Population)
    (switchPrior Q n : Measure Population)).toReal

theorem uniform_slab_diffuse :
    (equalMeanSlab uniformWeight 0 : Measure Population) {point high} = 0 :=
  volume_no_atom (equalMeanSlab_volume uniformWeight_volume 0) zero_lt_one
    (by simp [meanGap, point_moment, high])

theorem priorKL_sum (hp : (P n).val ∈ Ioo (0 : ℝ) 1) (hq : (Q n).val ∈ Ioo (0 : ℝ) 1) :
    priorKL P Q n + priorKL Q P n =
      ((P n).val - (Q n).val) * (log (atomOdds (P n)) - log (atomOdds (Q n))) :=
  spike_kl_sum uniform_slab_diffuse hp hq

theorem WindowOdds.mass_decay (hp : WindowOdds S P v) (hs : Pooled S 1) (hr : r + v < 0)
    (k : ℕ) :
    Tendsto (fun n => exp (r * √(log (S.exposure n))) * √(log (S.exposure n)) ^ k *
      (P n).val) atTop (𝓝 0) := by
  have ht := subcritical_decay (window_root_log.comp hs.exposure)
    (hp.interior.mono fun _ hn => atomOdds_pos hn) hp.limit hr k
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (by positivity) (P n).property.1) ?_ ht
  filter_upwards [hp.interior] with n hn
  exact mul_le_mul_of_nonneg_left (le_div_iff₀ (sub_pos.mpr hn.2) |>.mpr
    (mul_le_of_le_one_right hn.1.le (sub_le_self _ hn.1.le))) (by positivity)

theorem WindowOdds.vanishes (hp : WindowOdds S P v) (hs : Pooled S 1) (hv : v < 0) :
    Tendsto (fun n => (P n).val) atTop (𝓝 0) := by
  simpa using hp.mass_decay hs (r := 0) (by simpa) 0

theorem WindowOdds.kl_decay (hp : WindowOdds S P v) (hq : WindowOdds S Q z)
    (hs : Pooled S 1) (hr : r + max v z < 0) :
    Tendsto (fun n => exp (r * √(log (S.exposure n))) * (priorKL P Q n + priorKL Q P n))
      atTop (𝓝 0) := by
  have hv : r + v < 0 := lt_of_le_of_lt (by gcongr; exact le_max_left _ _) hr
  have hz : r + z < 0 := lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hr
  have ht := ((hp.mass_decay hs hv 1).sub (hq.mass_decay hs hz 1)).mul (hp.limit.sub hq.limit)
  rw [sub_self, zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hp.interior, hq.interior, hs.exposure.eventually (eventually_gt_atTop 1)]
    with n h₁ h₂ hn
  have h := sqrt_pos.mpr (log_pos hn)
  rw [priorKL_sum h₁ h₂, pow_one]
  field_simp

theorem WindowOdds.merge (hp : WindowOdds S P v) (hq : WindowOdds S Q z)
    (hs : Pooled S 1) (hv : v < 0) (hz : z < 0) :
    MergesInKL (switchPrior P) (switchPrior Q) := by
  refine MergesInKL.of_real (hq.interior.mono fun n hn =>
    spike_kl_finite uniform_slab_diffuse (P n) hn) ?_
  have ht := hp.kl_decay hq hs (r := 0) (by simpa using max_lt hv hz)
  simp only [zero_mul, exp_zero, one_mul] at ht
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun _ => le_add_of_nonneg_right ENNReal.toReal_nonneg) ht

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
