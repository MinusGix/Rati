/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryIncrement

/-!
# Two different thresholds for ignoring the latent alternative

For latent prior odds ρ, the mean posterior probability of
the direct model tends to one precisely
when ρ log B → 0. Replacing the averaged cost by the direct answer
is negligible at the direct error scale precisely when ρ B → 0.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Filter MeasureTheory Set SingularLearningTheory BinaryEvidence Rati.Learning
open ProductModel (price share)
open scoped Topology

def omitted (ν : Measure ℝ) (ρ : ℝ) (n : ℕ) :=
  (reference n).expect (fun a => 1 - modelProb ν ρ n a)

def costChange (ν : Measure ℝ) (ρ : ℝ) (n : ℕ) :=
  (reference n).expect (fun a => |averaged ν ρ n a - fullDirect ν n a|)

private theorem threshold {T s y ρ : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 0 ≤ ρ n ∧ 1 ≤ T n ∧ T n ≤ s n ∧
      s n * price (ρ n) (T n) / 2 ≤ y n ∧ y n ≤ 2 * (s n * price (ρ n) (T n))) :
    Tendsto y atTop (𝓝 0) ↔ Tendsto (fun n => s n * ρ n) atTop (𝓝 0) := by
  constructor
  · intro hy
    have ht := hy.const_mul 8
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [h] with n hn using
        mul_nonneg (zero_le_one.trans (hn.2.1.trans hn.2.2.1)) hn.1
    filter_upwards [h, hy.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))]
      with n hn hl
    obtain ⟨hr, hT, hs, he, _⟩ := hn
    have hp := (ProductModel.price_mem hr hT).1
    have h₁ : price (ρ n) (T n) * T n ≤ 1/2 := by
      linarith only [he, hl, mul_le_mul_of_nonneg_left hs hp]
    have h₂ : ρ n ≤ 4 * price (ρ n) (T n) := by
      have ht := zero_lt_one.trans_le hT
      have hu : price (ρ n) (T n) * (2 + ρ n * T n) = ρ n :=
        div_mul_cancel₀ _ (by positivity)
      linarith only [hu, mul_le_mul_of_nonneg_left h₁ hr]
    linarith only [he, mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (hT.trans hs))]
  · intro hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy ?_ ?_
    · filter_upwards [h] with n hn
      obtain ⟨hr, hT, hs, he, _⟩ := hn
      exact (div_nonneg (mul_nonneg (zero_le_one.trans (hT.trans hs))
        (ProductModel.price_mem hr hT).1) (by norm_num)).trans he
    filter_upwards [h] with n hn
    obtain ⟨hr, hT, hs, _, he⟩ := hn
    have hp := zero_lt_one.trans_le hT
    have h₂ : 2 * price (ρ n) (T n) ≤ ρ n := by
      rw [price, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [(by positivity : 0 ≤ ρ n ^ 2 * T n)]
    linarith only [he, mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (hT.trans hs))]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {b p q : ℝ} {ρ : ℕ → ℝ}
  (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q)
  (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b) (hρ : ∀ᶠ n in atTop, 0 ≤ ρ n)

include hν hb ha hρ

theorem weight_threshold :
    Tendsto (fun n => omitted ν (ρ n) n) atTop (𝓝 0) ↔
    Tendsto (fun n => logInfo b n * ρ n) atTop (𝓝 0) := by
  obtain ⟨C, hC, ht⟩ := uniform_mixture_error hν hb ha
  refine threshold (T := logInfo b) ?_
  filter_upwards [hρ, ht, (logInfo_atTop hb).eventually (eventually_ge_atTop 1),
    (logInfo_atTop hb).eventually (eventually_ge_atTop (2*C))] with n hr hn hT hl
  refine ⟨hr, hT, le_rfl, ?_⟩
  have hp := zero_le_one.trans hT
  let P := modelProb ν (ρ n) n
  let u := price (ρ n) (logInfo b n)
  let Q := share (ρ n) (logInfo b n)
  have he : Q + u * logInfo b n = 1 := ProductModel.share_price hr hp
  have h₁ : (reference n).expect (fun a => P a - Q) ≤ C * u :=
    ((reference n).expect_mono fun a => le_abs_self (P a - Q)).trans (hn _ hr).2.1
  have h₂ : (reference n).expect (fun a => Q - P a) ≤ C * u :=
    ((reference n).expect_mono fun a => show Q - P a ≤ |P a - Q| by
      rw [abs_sub_comm]; exact le_abs_self _).trans (hn _ hr).2.1
  rw [ProbDist.expect_sub, ProbDist.expect_const] at h₁ h₂
  change logInfo b n * u / 2 ≤ (reference n).expect (fun a => 1 - P a) ∧
    (reference n).expect (fun a => 1 - P a) ≤ 2 * (logInfo b n * u)
  rw [ProbDist.expect_sub, ProbDist.expect_const]
  have hu : 0 ≤ u := (ProductModel.price_mem hr hT).1
  constructor <;> linarith only [h₁, h₂, he, mul_le_mul_of_nonneg_right hl hu, mul_nonneg hp hu]

theorem cost_threshold :
    Tendsto (fun n => endpointStrength b n * costChange ν (ρ n) n) atTop (𝓝 0) ↔
    Tendsto (fun n => endpointStrength b n * ρ n) atTop (𝓝 0) := by
  obtain ⟨C, hC, ht⟩ := increment_error hν hb ha
  refine threshold (T := logInfo b) ?_
  filter_upwards [hρ, ht, (logInfo_atTop hb).eventually (eventually_ge_atTop 1),
    (logInfo_atTop hb).eventually (eventually_ge_atTop (2*C)),
    (endpoint_atTop hb).eventually (eventually_gt_atTop 0)] with n hr hn hT hl hB
  have hu : logInfo b n ≤ endpointStrength b n :=
    (Real.log_le_sub_one_of_pos hB).trans (sub_le_self _ zero_le_one)
  refine ⟨hr, hT, hu, ?_⟩
  let Y (a : Row n) := averaged ν (ρ n) n a - fullDirect ν n a
  let u := price (ρ n) (logInfo b n)
  have hp : 0 ≤ u := (ProductModel.price_mem hr hT).1
  have he : (reference n).expect (fun a => |Y a - u|) ≤ u * (1/2) :=
    (hn _ hr).trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (zero_lt_one.trans_le hT)).mpr (by linarith)) hp)
  have h₁ := (reference n).expect_mono fun a =>
    show u - |Y a| ≤ |Y a - u| by linarith only [neg_le_abs (Y a - u), le_abs_self (Y a)]
  have h₂ := (reference n).expect_mono fun a =>
    show |Y a| - u ≤ |Y a - u| by
      linarith only [abs_sub_abs_le_abs_sub (Y a) u, abs_of_nonneg hp]
  rw [ProbDist.expect_sub, ProbDist.expect_const] at h₁ h₂
  change endpointStrength b n * u / 2 ≤
      endpointStrength b n * (reference n).expect (fun a => |Y a|) ∧
    endpointStrength b n * (reference n).expect (fun a => |Y a|) ≤ 2 * (endpointStrength b n * u)
  rw [mul_div_assoc, mul_left_comm (2 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hB.le,
    mul_le_mul_of_nonneg_left (by linarith) hB.le⟩

end Rati.SLT.DiscountProbe.Ages
