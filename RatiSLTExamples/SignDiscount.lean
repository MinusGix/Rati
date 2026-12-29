/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EarlySign
import RatiSLTExamples.ReflectedPrice

/-! # A strict decrease in prediction risk from a single sign

Start with the no-data mixture of actions. Tilt the probability
of the expensive action by a small multiple of the sign. Extreme
stakes occur near endpoints where the sign has the right bias.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Real Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
open BinaryDecision
variable {x y d t q g : ℝ}

theorem gap_mean_range (hc : 0 < c) (μ : Population) :
    gap c μ ≤ 2 * (1 + moment 1 μ) ∧ -gap c μ ≤ c * (2 * (1 - moment 1 μ)) := by
  have hu (b) : utility c μ b ≤ 0 := by
    rw [utility_eq]
    have hh : 0 ≤ price c b := by cases b <;> simp [price, hc.le]
    exact integral_nonpos fun _ => mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hh) (sq_nonneg _)
  have hp := hu true
  have hn := hu false
  have he := (moment_two_mem μ).2
  rw [gap]
  constructor
  · rw [utility_moments c μ false]
    norm_num [price, sign]
    linarith only [hp, he]
  rw [neg_sub, utility_moments c μ true]
  norm_num [price, sign]
  linarith only [hn, mul_le_mul_of_nonneg_left he hc.le]

/-- The expected response y is close to its endpoint t when
the mean x is close to one. Large stakes force that proximity. -/
private theorem endpoint_bound (hd : 0 ≤ d) (ht : t ≤ 1) (ha : 1 + 2 * d ≤ a)
    (hg : 0 ≤ g) (hu : g ≤ 2 * (1 + x)) (hx : x ≤ 1) (hy : t - d * (1 - x) ≤ y) :
    g * (a - y) ≤ 4 * (a - t) := by
  have he : 2 * d ≤ a - t := by linarith
  have hb : 0 ≤ a - t := by linarith
  have hl : g ≤ 4 := by linarith
  have hh : g * d ≤ 2 * (a - t) := by
    linarith only [mul_le_mul_of_nonneg_right hl hd, he]
  linarith only [mul_le_mul_of_nonneg_left hy hg, mul_le_mul_of_nonneg_right hu hb,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx)]

def signChance (c d y : ℝ) := (1 + 2 * d + y) / ((1 + 2 * d) * (1 + c))

theorem signChance_mem (hc : 1 ≤ c) (hd : 0 ≤ d) (hy : |y| ≤ 1) :
    signChance c d y ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 < c := by linarith
  rw [signChance, mem_Icc, div_le_one (by positivity)]
  exact ⟨div_nonneg (by linarith only [hd, (abs_le.mp hy).1]) (by positivity),
    by nlinarith only [hc, hd, (abs_le.mp hy).2]⟩

theorem signChance_regret (hc : 1 ≤ c) (hd : 0 ≤ d) (μ : Population) :
    regret (gap c μ) (signChance c d (linkedMoment d 1 μ)) ≤
      4 * ((1 + 2 * d) * c - tanh d) / ((1 + 2 * d) * (1 + c)) := by
  let A := 1 + 2 * d
  let Y := linkedMoment d 1 μ
  have hp := zero_lt_one.trans_le hc
  have ht := (le_abs_self _).trans (tanh_abs_le_one d)
  have ht' : 0 ≤ tanh d := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hd) (cosh_pos _).le
  have hh := linked_first_endpoints hd μ
  have hm := abs_le.mp (mean_signal_bound μ)
  have hr := gap_mean_range hp μ
  have hA : 0 < A := by unfold A; positivity
  change regret (gap c μ) ((A + Y) / (A * (1 + c))) ≤ 4 * (A * c - tanh d) / (A * (1 + c))
  rcases le_total 0 (gap c μ) with hg | hg
  · have hv := endpoint_bound hd ht (le_mul_of_one_le_right hA.le hc) hg hr.1 hm.2 hh.1
    rw [regret_positive hg,
      show 1 - (A + Y) / (A * (1 + c)) = (A * (1 + c) - (A + Y)) / (A * (1 + c)) by
        rw [sub_div, div_self (by positivity)],
      ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    change gap c μ * (A * (1 + c) - (A + linkedMoment d 1 μ)) ≤ _
    linarith only [hv]
  have hs : -gap c μ / c ≤ 2 * (1 + -moment 1 μ) := by
    rw [div_le_iff₀ hp]
    linarith only [hr.2]
  have he := endpoint_bound hd ht (le_refl A)
    (div_nonneg (neg_nonneg.mpr hg) hp.le) hs (by linarith only [hm.1])
    (show tanh d - d * (1 - -moment 1 μ) ≤ -linkedMoment d 1 μ by
      rw [sub_neg_eq_add]
      exact hh.2)
  rw [sub_neg_eq_add, div_mul_eq_mul_div, div_le_iff₀ hp] at he
  rw [regret_negative hg, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
  change -gap c μ * (A + linkedMoment d 1 μ) ≤ _
  linarith only [he, le_mul_of_one_le_right ht' hc]

theorem signChance_expect {Y : Type*} [Fintype Y] (P : ProbDist Y ℝ)
    (c d g : ℝ) (z : Y → ℝ) :
    P.expect (fun w => regret g (signChance c d (z w))) =
      regret g (signChance c d (P.expect z)) := by
  simp only [regret, signChance, div_eq_mul_inv, ProbDist.expect_sub, ProbDist.expect_const,
    ProbDist.expect_const_mul, ProbDist.expect_mul_const, ProbDist.expect_add]

theorem early_gain {i : ℕ} (hi : i < n) (hm : 0 < S.m i) (hN : 0 < S.N i) (hc : 1 ≤ c) :
    relative S n c ≤ 1 - (tanh |S.d i| / (1 + 2 * |S.d i|)) / c := by
  have hp := zero_lt_one.trans_le hc
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  let d := |S.d i|
  have hd : 0 ≤ d := abs_nonneg _
  rw [relative, div_le_iff₀ (baseline_pos hp)]
  obtain ⟨z, hz, he⟩ := S.early_sign hi hm hN
  let f (w) := Choice.draw false true (signChance c d (z w)) (signChance_mem hc hd (hz w))
  refine ciSup_le fun prior => (S.pooledFamily n).optimalRisk_le_rule (d := f)
    (bounded_regret (utility_continuous c)) fun μ => ?_
  simp only [f, binary_mixed_loss]
  rw [signChance_expect, show (S.pooledFamily n).law = S.pooled n from rfl, he]
  refine (signChance_regret hc hd μ).trans_eq ?_
  change _ = (1 - tanh d / (1 + 2 * d) / c) * baseline c
  rw [baseline]
  field_simp

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
