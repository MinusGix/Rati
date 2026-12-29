/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionTransition
import RatiSLT.MeanPrecision

/-! # Trading sampling error against unequal costs

An attained mean precision matching the information lower bound
determines the joint regret order. A simple sufficient condition
for this result is summability of the sixth powers of the
mismatches over people.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
open Asymptotics
variable {t : ℕ → ℝ}

theorem cost_near (h : Tendsto C atTop (𝓝 1)) :
    ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2 :=
  h.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

theorem risk_rate (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2)
    (hm : MeanPrecision (oneSign N d) t)
    {b : ℝ} (hb : 0 < b)
    (ht : ∀ᶠ n in atTop, 0 ≤ t n ∧ t n ≤ b * signScale N d n) :
    (fun n => risk (oneSign N d) n (C n)) =Θ[atTop] fun n => |C n - 1| + t n := by
  obtain ⟨K, hk, he⟩ := hm
  have hl : ∀ᶠ n in atTop, 0 ≤ risk (oneSign N d) n (C n) := by
    filter_upwards [hc] with n hn
    have h := noiseScale_pos (signBudget_nonneg N d n)
    exact le_trans (by positivity) (one_sign_lower N d n hn)
  constructor
  · refine isBigO_iff.mpr ⟨1 + 6 * K, ?_⟩
    filter_upwards [hc, ht, he, hl] with n hn ht' hz hl'
    obtain ⟨z, hz⟩ := hz
    simp only [Real.norm_eq_abs, abs_of_nonneg hl',
      abs_of_nonneg (add_nonneg (abs_nonneg (C n - 1)) ht'.1)]
    refine (risk_le_mean hz (by linarith only [hn.1] : 0 < C n)).trans ?_
    have h := mul_le_mul_of_nonneg_right hn.2 (mul_nonneg hk.le ht'.1)
    linarith only [h, abs_nonneg (C n - 1), mul_nonneg hk.le (abs_nonneg (C n - 1)), ht'.1]
  refine isBigO_iff.mpr ⟨16 * (1 + b), ?_⟩
  filter_upwards [hc, ht, hl] with n hn ht' hl'
  simp only [Real.norm_eq_abs, abs_of_nonneg hl',
    abs_of_nonneg (add_nonneg (abs_nonneg (C n - 1)) ht'.1)]
  have hu := one_sign_lower N d n hn
  linarith only [ht'.2, hu, mul_le_mul_of_nonneg_left hu hb.le,
    mul_nonneg hb.le (abs_nonneg (C n - 1)), (signScale_pos N d n).le]

theorem rate_from_mean (hc : Tendsto C atTop (𝓝 1))
    (hm : MeanPrecision (oneSign N d) (signScale N d)) :
    (fun n => risk (oneSign N d) n (C n)) =Θ[atTop]
      fun n => |C n - 1| + signScale N d n :=
  risk_rate (cost_near hc) hm one_pos
    (.of_forall fun n => ⟨(signScale_pos N d n).le, by rw [one_mul]⟩)

theorem slope_from_mean (hm : ∀ i, S.m i = 1) (he : MeanPrecision S t)
    (hc : Tendsto C atTop (𝓝[≠] 1))
    (ht : Tendsto (fun n => t n / |C n - 1|) atTop (𝓝 0)) :
    Tendsto (fun n => risk S n (C n) / |C n - 1|) atTop (𝓝 (1 / 4)) := by
  obtain ⟨K, _, he⟩ := he
  refine joint_slope (e := fun n => K * t n) hm he hc ?_
  simpa only [mul_zero, ← mul_div_assoc] using ht.const_mul K

theorem sixth_rate (hc : Tendsto C atTop (𝓝 1))
    (h : Summable fun i => (N i : ℝ) * d i ^ 6) :
    (fun n => risk (oneSign N d) n (C n)) =Θ[atTop]
      fun n => |C n - 1| + signScale N d n :=
  rate_from_mean hc (meanPrecision_sixth h)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
