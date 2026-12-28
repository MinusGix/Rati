/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LatentMargin

/-! # When do decisions switch forever?

For growing histories of a bounded feedback rule, resolve the endpoint
at each learner's natural price and the leading upper envelope for the
direct cost. Every crossing below is strict, so tie breaking is immaterial.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open NormalBand Local
variable {b c x y : ℝ}

def Switches (cost price : ℕ → ℝ) : Prop :=
  (∃ᶠ n in atTop, cost n < price n) ∧ (∃ᶠ n in atTop, price n < cost n)

def latentPrice (t b : ℝ) := 1 / Real.log t + b / Real.log t ^ 2

theorem direct_switches (h : H.Typical X ω) (b : ℝ) :
    Switches (fun n => H.directPath X n ω) (fun n => b / H.timePath X n ω) ↔ 1 < b := by
  have ht (n) := zero_lt_two.trans_le (H.time_ge X n ω)
  constructor
  · intro hs
    obtain ⟨n, hn, hu⟩ := (hs.1.and_eventually h.direct_strict).exists
    rw [lt_div_iff₀ (ht n), mul_comm] at hn
    exact hu.trans hn
  intro hb
  constructor
  · refine (h.direct_lower.frequent b hb).mono fun n hn => ?_
    rwa [lt_div_iff₀ (ht n), mul_comm]
  refine (h.direct_high b).mono fun n hn => ?_
  rwa [div_lt_iff₀ (ht n), mul_comm]

private theorem latent_lt {t u : ℝ} (ht : 0 < Real.log t) :
    u < latentPrice t b ↔ Real.log t * (Real.log t * u - 1) < b := by
  rw [latentPrice, ← mul_lt_mul_iff_right₀ (sq_pos_of_pos ht), mul_add,
    mul_div_cancel₀ _ (sq_pos_of_pos ht).ne', sq, mul_assoc _ _ (1 / Real.log t),
    mul_div_cancel₀ _ ht.ne']
  constructor <;> intro h <;> linarith only [h]

private theorem lt_latent {t u : ℝ} (ht : 0 < Real.log t) :
    latentPrice t b < u ↔ b < Real.log t * (Real.log t * u - 1) := by
  rw [latentPrice, ← mul_lt_mul_iff_right₀ (sq_pos_of_pos ht), mul_add,
    mul_div_cancel₀ _ (sq_pos_of_pos ht).ne', sq, mul_assoc _ _ (1 / Real.log t),
    mul_div_cancel₀ _ ht.ne']
  constructor <;> intro h <;> linarith only [h]

theorem latent_switches (h : H.Typical X ω) (b : ℝ) :
    Switches (fun n => H.latentPath X n ω) (fun n => latentPrice (H.timePath X n ω) b) ↔
      -Real.eulerMascheroniConstant - Real.log 2 < b := by
  have ht (n) := Real.log_pos (lt_of_lt_of_le (by norm_num) (H.time_ge X n ω))
  constructor
  · intro hs
    obtain ⟨n, hn, hu⟩ := (hs.1.and_eventually h.approx.latent_strict).exists
    rw [← logShift_zero]
    exact hu.trans ((latent_lt (ht n)).mp hn)
  intro hb
  exact ⟨(h.latent_lower.frequent _ hb).mono fun n hn => (latent_lt (ht n)).mpr hn,
    (h.latent_high b).mono fun n hn => (lt_latent (ht n)).mpr hn⟩

theorem direct_peaks (h : H.Typical X ω) (hc : 0 < c) (hc' : c < 2) :
    Switches (fun n => H.directPath X n ω)
      (fun n => c * Real.log (Real.log (H.timePath X n ω)) / H.timePath X n ω) := by
  have ht (n) := zero_lt_two.trans_le (H.time_ge X n ω)
  constructor
  · have he := (h.lil.loglog_top.const_mul_atTop hc).eventually (eventually_gt_atTop 2)
    refine ((h.direct_lower.frequent 2 (by norm_num)).and_eventually he).mono fun n hn => ?_
    rw [lt_div_iff₀ (ht n), mul_comm]
    exact hn.1.trans hn.2
  refine ((h.direct_upper.frequent c hc').and_eventually
    (h.lil.loglog_top.eventually (eventually_gt_atTop 0))).mono fun n hn => ?_
  rw [div_lt_iff₀ (ht n), mul_comm (H.directPath _ _ _)]
  exact (lt_div_iff₀ hn.2).mp hn.1

theorem switching_history [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (hd : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      (∀ b, Switches (fun n => H.directPath X n ω)
        (fun n => b / H.timePath X n ω) ↔ 1 < b) ∧
      (∀ b, Switches (fun n => H.latentPath X n ω)
        (fun n => latentPrice (H.timePath X n ω) b) ↔
          -Real.eulerMascheroniConstant - Real.log 2 < b) := by
  filter_upwards [(follows_fair hiid H).ae_typical hd] with ω hω ht
  exact ⟨direct_switches (hω ht), latent_switches (hω ht)⟩

end Rati.SLT.DiscountProbe.ProbePlan
