/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionModulus
import RatiSLT.BinaryRisk

/-! # Regret at arbitrary horizons under varying costs

For a moderate price ratio, the gap modulus, the sum of the
weighted moment moduli, and the worst prior regret give the
same rate without any restriction on numbers of records.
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
open Panels Asymptotics

local instance : Nonempty Population := ⟨neutral⟩

theorem gap_range (hc : 0 < c) (μ : Population) :
    gap c μ ∈ Icc (-(4 * c)) 4 := by
  have h (a) : utility c μ a ∈ Icc (-(4 * price c a)) 0 := by
    let f (x : Signal) := -price c a * (x.val - sign a) ^ 2
    have hi : Integrable f (μ : Measure Signal) :=
      (show Continuous f by unfold f; fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hp : 0 ≤ price c a := by cases a <;> simp [price, hc.le]
    have hl (x : Signal) : -(4 * price c a) ≤ f x := by
      have hx : (x.val - sign a) ^ 2 ≤ 4 := by
        have hb := abs_le.mp (signal_bound x)
        cases a <;> norm_num [sign] <;> nlinarith only [hb.1, hb.2]
      unfold f
      linarith only [mul_le_mul_of_nonneg_left hx hp]
    rw [utility_eq]
    refine ⟨?_, integral_nonpos fun _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp)
      (sq_nonneg _)⟩
    simpa only [f, integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const _) hi hl
  have ht := h true
  have hf := h false
  simp only [price, Bool.false_eq_true, ↓reduceIte, mul_one, mem_Icc] at ht hf
  unfold gap
  constructor <;> linarith only [ht.1, ht.2, hf.1, hf.2]

theorem gap_le_risk (S : Schedule) (n : ℕ) (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    S.modulus n (gap c) ≤ 48 * risk S n c := by
  have hc' : 0 < c := by linarith only [hc.1]
  have hl : gap c (point low) = -(4 * c) := by rw [gap_point]; norm_num [atSignal, low]; ring
  have hu : gap c (point high) = 4 := by rw [gap_point]; norm_num [atSignal, high]; ring
  have h₁ := modulus_le_opposition (S.people n) (S.person_continuous n) (S.person_affine n)
    (continuous_gap c) (affine_gap c) hl hu (gap_range hc') (t := 1/3) (by constructor <;> norm_num)
    (by linarith only [hc.1]) (by linarith only [hc.2])
  have h₂ : opposition (S.people n) (S.person n) (gap c) ≤ 8 * risk S n c :=
    opposition_lower (P := S.pooledFamily n) (S.pooled_joint n) (S.person_continuous n)
      (utility_continuous c)
  unfold Schedule.modulus
  linarith only [h₁, h₂]

theorem risk_bounds (S : Schedule) (n : ℕ) (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    uncertainty S n c / 96 ≤ risk S n c ∧ risk S n c ≤ uncertainty S n c := by
  have h := gap_uncertainty S n (show 0 < c by linarith only [hc.1])
  exact ⟨by linarith only [h.2, gap_le_risk S n hc], (risk_le_gap S n c).trans h.1⟩

theorem uncertainty_rate (S : Schedule) (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    (fun n => risk S n (C n)) =Θ[atTop] fun n => uncertainty S n (C n) := by
  have h (n) (hn : C n ∈ Icc (1 / 2 : ℝ) 2) :
      0 ≤ risk S n (C n) ∧ 0 ≤ uncertainty S n (C n) := by
    have hg := S.modulus_nonneg n (continuous_gap (C n))
    exact ⟨by linarith only [hg, gap_le_risk S n hn], hg.trans
      (gap_uncertainty S n (show 0 < C n by linarith only [hn.1])).1⟩
  constructor
  · refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hc] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (h n hn).1, abs_of_nonneg (h n hn).2, one_mul]
    exact (risk_bounds S n hn).2
  refine isBigO_iff.mpr ⟨96, ?_⟩
  filter_upwards [hc] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (h n hn).1, abs_of_nonneg (h n hn).2]
  linarith only [(risk_bounds S n hn).1]

theorem mean_le_risk (S : Schedule) (n : ℕ) (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    S.modulus n (moment 1) ≤ 16 * risk S n c := by
  have hc' : 0 < c := by linarith only [hc.1]
  obtain ⟨μ, ν, hμ, he⟩ := S.modulus_attained n (continuous_moment 1)
  have ht := (gap_split S n hc').mp le_rfl μ ν hμ
  rw [he]
  have h := mul_le_mul_of_nonneg_right hc.1 (abs_nonneg (moment 1 μ - moment 1 ν))
  linarith only [ht, gap_le_risk S n hc, h, le_abs_self (moment 1 μ - moment 1 ν),
    mul_nonneg (abs_nonneg (c - 1)) (abs_nonneg (moment 2 μ - moment 2 ν))]

theorem single_bounds (hm : ∀ i, S.m i = 1) (n : ℕ) (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    (|c - 1| + S.modulus n (moment 1)) / 24 ≤ risk S n c ∧
      risk S n c ≤ |c - 1| / 4 + 2 * (1 + c) * S.modulus n (moment 1) := by
  have hc' : 0 < c := by linarith only [hc.1]
  obtain ⟨z, hz⟩ := S.modulus_estimate n (continuous_moment 1) (affine_mean (power_integrable _))
  exact ⟨by linarith only [mean_le_risk S n hc, (residual_lower hc).trans (cost_floor hm n hc')],
    risk_le_mean hz hc'⟩

theorem single_rate (hm : ∀ i, S.m i = 1)
    (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    (fun n => risk S n (C n)) =Θ[atTop]
      fun n => |C n - 1| + S.modulus n (moment 1) := by
  have h (n) : 0 ≤ |C n - 1| + S.modulus n (moment 1) :=
    add_nonneg (abs_nonneg _) (S.modulus_nonneg n (continuous_moment _))
  have hp (n) (hn : C n ∈ Icc (1 / 2 : ℝ) 2) : 0 ≤ risk S n (C n) :=
    (div_nonneg (h n) (by norm_num : (0 : ℝ) ≤ 24)).trans (single_bounds hm n hn).1
  constructor
  · refine isBigO_iff.mpr ⟨6, ?_⟩
    filter_upwards [hc] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (hp n hn), abs_of_nonneg (h n)]
    linarith only [(single_bounds hm n hn).2, abs_nonneg (C n - 1),
      mul_le_mul_of_nonneg_right hn.2 (S.modulus_nonneg n (continuous_moment 1))]
  refine isBigO_iff.mpr ⟨24, ?_⟩
  filter_upwards [hc] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (hp n hn), abs_of_nonneg (h n)]
  linarith only [(single_bounds hm n hn).1]

theorem slope_from_modulus (hm : ∀ i, S.m i = 1) (hc : Tendsto C atTop (𝓝[≠] 1))
    (ht : Tendsto (fun n => S.modulus n (moment 1) / |C n - 1|) atTop (𝓝 0)) :
    Tendsto (fun n => risk S n (C n) / |C n - 1|) atTop (𝓝 (1 / 4)) :=
  slope_from_mean hm S.modulus_mean hc ht

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
