/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AsymmetricPrediction

/-! # Exact regret under two indistinguishable populations

Choose the same signed atom in both populations, then put the
remaining weight either at zero or at a symmetric pair of extremes.
The atom's weight is chosen so that the two gaps are opposite.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
open Rati.Math

theorem utility_moments (c : ℝ) (μ : Population) (a : Bool) :
    utility c μ a = -price c a *
      (1 + moment 2 μ - 2 * sign a * moment 1 μ) := by
  have he (x : Signal) : (x.val - sign a) ^ 2 =
      1 + power 2 x - 2 * sign a * power 1 x := by
    simp only [power, pow_one]
    nlinarith only [sign_sq a]
  rw [utility_eq, integral_const_mul]
  simp_rw [he]
  have h₁ := power_integrable 1 μ
  have h₂ := power_integrable 2 μ
  have h₀ : Integrable (fun x => 1 + power 2 x) (μ : Measure Signal) :=
    (integrable_const _).add h₂
  rw [integral_sub h₀ (h₁.const_mul _),
    integral_add (integrable_const _) h₂, integral_const_mul, integral_const, probReal_univ,
    one_smul]
  rfl

def gap (c : ℝ) (μ : Population) := utility c μ true - utility c μ false

theorem gap_eq (c : ℝ) (μ : Population) : gap c μ =
    2 * (1 + c) * moment 1 μ - (c - 1) * (1 + moment 2 μ) := by
  simp only [gap, utility_moments, price, sign]
  simp
  ring

/-- No action's value, or even the informed maximum, can be
consistently estimated from one sign per person at equal costs. -/
theorem value_hidden (hm : ∀ i, S.m i = 1) :
    (∀ a, ¬ ∃ R, Consistent S.pooled (fun μ => utility 1 μ a) R) ∧
    ¬ ∃ R, Consistent S.pooled (fun μ => finMax (utility 1 μ)) R := by
  have he : ∀ k, Odd k → moment k neutral = moment k extremes := by
    intro k hk
    rw [extremes, moment,
      populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
    simp [neutral, zeroSignal, populationMean, point, high, low, power, hk.neg_one_pow,
      zero_pow hk.pos.ne']
  have hn (f : Population → ℝ) (h : f neutral ≠ f extremes) :
      ¬ ∃ R, Consistent S.pooled f R := by
    rintro ⟨R, hr⟩
    have ht := hr.separates (dist_pos.mpr h)
    simp only [pooled_single_law hm he, tvDist_self, sub_zero] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  have hl : utility 1 neutral = fun _ => -1 := by
    funext a
    rw [utility_moments]
    norm_num [moment, neutral, populationMean, power, zeroSignal, price]
  have hr : utility 1 extremes = fun _ => -2 := by
    funext a
    norm_num [utility_moments, extremes_mean, extremes_second, price]
  exact ⟨fun a => hn _ (by simp [hl, hr]),
    hn _ (by simp [hl, hr, finMax_const])⟩

def side (c : ℝ) := if c < 1 then low else high

def mass (c : ℝ) := 3 * |c - 1| / (4 * (1 + c) - |c - 1|)

theorem abs_gap_lt (hc : 0 < c) : |c - 1| < 1 + c := abs_lt.mpr ⟨by linarith, by linarith⟩

theorem denom_pos (hc : 0 < c) : 0 < 4 * (1 + c) - |c - 1| := by
  linarith [abs_gap_lt hc]

theorem mass_nonneg (hc : 0 < c) : 0 ≤ mass c :=
  div_nonneg (by positivity) (denom_pos hc).le

theorem mass_lt (hc : 0 < c) : mass c < 1 := by
  rw [mass, div_lt_one (denom_pos hc)]
  linarith [abs_gap_lt hc]

theorem mass_balance (hc : 0 < c) :
    4 * (1 + c) * mass c * (side c).val = (3 + mass c) * (c - 1) := by
  have h : mass c * (4 * (1 + c) - |c - 1|) = 3 * |c - 1| :=
    div_mul_cancel₀ _ (denom_pos hc).ne'
  by_cases h' : c < 1
  · rw [abs_of_neg (sub_neg.mpr h')] at h
    rw [side, ite_eq_left h', show low.val = -1 from rfl]
    linarith only [h]
  rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h'))] at h
  rw [side, ite_eq_right h', show high.val = 1 from rfl]
  linarith only [h]

def alternative (hc : 0 < c) (b : Bool) :=
  path (if b then extremes else neutral) (point (side c))
    ⟨mass c, mass_nonneg hc, (mass_lt hc).le⟩

theorem alternative_moment (hc : 0 < c) (b : Bool) (j : ℕ) :
    moment j (alternative hc b) =
      (1 - mass c) * moment j (if b then extremes else neutral) + mass c * (side c).val ^ j := by
  rw [alternative, path_moment, point_moment]

theorem opposite_gap (hc : 0 < c) (b : Bool) :
    gap c (alternative hc b) = -sign b * ((c - 1) * (1 - mass c) / 2) := by
  have hq : (side c).val ^ 2 = 1 := by unfold side; split <;> norm_num [high, low]
  have hz (j : ℕ) (hj : 0 < j) : moment j neutral = 0 := by
    simp [neutral, zeroSignal, moment, populationMean, power, zero_pow hj.ne']
  rw [gap_eq, alternative_moment, alternative_moment, hq, pow_one]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, sign, extremes_mean,
    extremes_second, hz 1 one_pos, hz 2 (by decide)] <;> linarith only [mass_balance hc]

theorem alternative_law (hc : 0 < c) (hm : ∀ i, S.m i = 1)
    (n : ℕ) (b : Bool) :
    S.pooled n (alternative hc b) = S.pooled n (alternative hc false) := by
  refine pooled_single_law hm (fun j hj => ?_) n
  have he : moment j extremes = 0 := by
    rw [extremes, moment,
      populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
    simp [populationMean, point, high, low, power, hj.neg_one_pow]
  have hz : moment j neutral = 0 := by
    simp [neutral, zeroSignal, moment, populationMean, power, zero_pow hj.pos.ne']
  cases b <;> simp [alternative_moment, he, hz]

theorem alternative_regret (hc : 0 < c) (a : Bool) :
    ∑ b, actionRegret (utility c) (alternative hc b) a = |c - 1| * (1 - mass c) / 2 := by
  have ht (μ) : actionRegret (utility c) μ true = max 0 (-gap c μ) := by
    rw [actionRegret, finMax_bool, ← max_sub_sub_right, sub_self, gap, neg_sub]
  have hf (μ) : actionRegret (utility c) μ false = max (gap c μ) 0 := by
    rw [actionRegret, finMax_bool, ← max_sub_sub_right, sub_self, gap]
  let r := (c - 1) * (1 - mass c) / 2
  have he : |r| = |c - 1| * (1 - mass c) / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr (mass_lt hc).le),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hr : max r 0 + max (-r) 0 = |r| := by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  rw [Fintype.sum_bool, ← he, ← hr]
  cases a <;> simp only [ht, hf, opposite_gap, sign, Bool.false_eq_true, ↓reduceIte,
    neg_neg, neg_one_mul, one_mul, r] <;> ac_rfl

def residual (c : ℝ) := |c - 1| * (1 - mass c) / 4

theorem residual_pos (hc : 0 < c) (hn : c ≠ 1) : 0 < residual c :=
  div_pos (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (sub_pos.mpr (mass_lt hc))) (by norm_num)

/-- A single fixed two-point prior for each cost. No assumption
on mismatch, sample size, or behavior of the decision rule. -/
theorem irreducible (hc : 0 < c) (hm : ∀ i, S.m i = 1) (n : ℕ)
    (d : S.Retained n → Bool) :
    (S.pooledFamily n).policyRisk (listPrior (alternative hc) : Measure Population)
      (actionRegret (utility c)) d = residual c := by
  have h : ∀ b, (S.pooledFamily n).law (alternative hc b) =
      S.pooled n (alternative hc false) := alternative_law hc hm n
  rw [constant_list_risk _ h (alternative_regret hc), Fintype.card_bool]
  unfold residual
  push_cast
  ring

theorem residual_slope :
    Tendsto (fun c => residual c / |c - 1|) (𝓝[≠] (1 : ℝ)) (𝓝 (1/4)) := by
  have hm : ContinuousAt mass 1 := by
    have h₁ : Continuous (fun c : ℝ => 3 * |c - 1|) := by fun_prop
    have h₂ : Continuous (fun c : ℝ => 4 * (1 + c) - |c - 1|) := by fun_prop
    exact h₁.continuousAt.div h₂.continuousAt (denom_pos one_pos).ne'
  have hv : ContinuousAt (fun c => (1 - mass c) / 4) 1 :=
    (continuousAt_const.sub hm).div_const _
  have hz : mass 1 = 0 := by norm_num [mass]
  have hh := hv.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ))
  simp only [hz, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hp : |c - 1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hc)
  unfold residual
  field_simp

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
