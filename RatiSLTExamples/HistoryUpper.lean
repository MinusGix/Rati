/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryGeometry
import RatiSLTExamples.HistoryMixture

/-!
# A mean bound uniform in the endpoint

The same power of n that controls the score at α relative to the
maximum partial score at b also lower bounds the information ratio,
up to a constant. Thus a single maximal inequality suffices for any
speed mixture with support in [0,b], even if selected using the data.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory Rati.Learning
open scoped ENNReal

variable {b α : ℝ} {n : ℕ}

theorem strength_ratio (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hb : b ≤ 1 / 2) (ha : α ≤ b) :
    (n : ℝ) ^ (b-α) * endpointStrength b n ≤ 6 * endpointStrength α n := by
  have ht := mul_le_mul_of_nonneg_left (tail_fraction hn hl hb)
    (by positivity : 0 ≤ (n : ℝ) ^ (b-α))
  refine ht.trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 6)
  rw [strength, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [tailWeights]
  split_ifs with hi
  · simp [sq_nonneg]
  have h := pow_le_pow_left₀ (by unfold cumulative decay; positivity)
    (late_factor ha (le_of_not_gt hi)) 2
  rwa [mul_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h

def endpointEnvelope (b : ℝ) (n : ℕ) (a : ℕ → Bool) :=
  6 / endpointStrength b n + (12 * (maxScore b a n / endpointStrength b n)) ^ 2

theorem endpoint_envelope (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hb : b ≤ 1 / 2) (ha : α ≤ b)
    (hp : 0 < endpointStrength b n) (a : ℕ → Bool) :
    let t := 2 + strength (cumulative (decay α) n)
    let s := score (cumulative (decay α) n) 0 (fun i => a i)
    (1 + t⁻¹ * s ^ 2) / t ≤ endpointEnvelope b n a := by
  intro t s
  have ht : 0 < t := by unfold t; have := strength_nonneg (cumulative (decay α) n); linarith
  have he : (n : ℝ) ^ (b-α) * endpointStrength b n ≤ 6 * t :=
    (strength_ratio hn hl hb ha).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by norm_num)) (by norm_num))
  have h₁ : 1 / t ≤ 6 / endpointStrength b n := by
    rw [div_le_div_iff₀ ht hp, one_mul]
    exact (le_mul_of_one_le_left hp.le (Real.one_le_rpow (by exact_mod_cast hn)
      (sub_nonneg.mpr ha))).trans he
  have h₂ : |s| / t ≤ 12 * (maxScore b a n / endpointStrength b n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht hp]
    have hm : 0 ≤ maxScore b a n := ProbDist.PartialSums.peak_nonneg _ _
    have hs : |s| ≤ _ := score_upper_at hn ha a
    linarith only [mul_le_mul_of_nonneg_right hs hp.le, mul_le_mul_of_nonneg_right he hm]
  have h₃ := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) ht.le) h₂ 2
  rw [div_pow, sq_abs] at h₃
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₃)
  field_simp

theorem endpoint_envelope_mean (hp : 0 < endpointStrength b n) :
    (fair n).expect (fun a => endpointEnvelope b n (extend a)) ≤
      582 / endpointStrength b n := by
  have he (a : Fin n → Bool) : endpointEnvelope b n (extend a) =
      6 / endpointStrength b n +
        (144 / endpointStrength b n ^ 2) * maxScore b (extend a) n ^ 2 := by
    unfold endpointEnvelope
    ring
  simp_rw [he]
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul]
  have hm : (fair n).expect (fun a => maxScore b (extend a) n ^ 2) ≤
      4 * endpointStrength b n := maxScore_sq b n
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hm (by positivity :
    0 ≤ 144 / endpointStrength b n ^ 2))).trans_eq ?_
  field_simp
  ring

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {f : W → ℝ}
  {l m : ℝ}

theorem endpoint_signal_mean (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f) (hx : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (b : ℝ), b ≤ 1 / 2 → ∀ n, 1 ≤ n → 4 ≤ logSize n →
      0 < endpointStrength b n → ∀ ν : (Fin n → Bool) → Measure ℝ,
      (∀ a, IsLocallyFiniteMeasure (ν a)) → (∀ a, ∀ᵐ α ∂ν a, α ≤ b) →
      (fair n).expect (fun a => mixedCost μ S (fun w => f w ^ 2) f (ν a) a) ≤
        C / endpointStrength b n := by
  obtain ⟨A, hA, he⟩ := signal_upper_of_ae h hS hμ hf hx
  refine ⟨A * 582, by positivity, fun b hb n hn hl hp ν hν ha => ?_⟩
  have hi (a : Fin n → Bool) : mixedCost μ S (fun w => f w ^ 2) f (ν a) a ≤
      A * endpointEnvelope b n (extend a) := by
    have := hν a
    refine he a (ν a) _ (by unfold endpointEnvelope; positivity) ?_
    filter_upwards [ae_restrict_of_ae (ha a)] with α hα
    simpa only [extend_fin] using endpoint_envelope hn hl hb hα hp (extend a)
  refine ((fair n).expect_mono hi).trans ?_
  rw [ProbDist.expect_const_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (endpoint_envelope_mean hp) hA.le

end Rati.SLT.DiscountProbe.Ages
