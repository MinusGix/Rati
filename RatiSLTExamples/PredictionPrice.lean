/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionFloor
import RatiSLT.PooledWorst
import RatiSLT.BinaryActionBounds

/-! # Sharp first-order price of an unequal penalty

If every person supplies one sign and the mean is learnable,
the limiting worst Bayes regret has a cusp at equal costs. The
slope with respect to absolute cost imbalance is one quarter.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}

def priceLimit (S : Schedule) (c : ℝ) :=
  limitingRisk S.pooledFamily (actionRegret (utility c))

theorem utility_continuous (c : ℝ) (a : Bool) : Continuous (fun μ => utility c μ a) :=
  polynomialAverage_continuous _

theorem price_limit (S : Schedule) (c : ℝ) :
    Tendsto (fun n => (S.pooledFamily n).worstRisk (actionRegret (utility c)))
      atTop (𝓝 (priceLimit S c)) :=
  pooled_worst_limit S (bounded_regret (utility_continuous c))

theorem price_attained (S : Schedule) (c : ℝ) :
    ∃ ρ : ProbabilityMeasure Population,
      Tendsto (fun n => (S.pooledFamily n).optimalRisk (ρ : Measure Population)
        (actionRegret (utility c))) atTop (𝓝 (priceLimit S c)) := by
  obtain ⟨ρ, _, h⟩ := pooled_worst_prior S (continuous_actionRegret (utility_continuous c))
    (actionRegret_nonneg _)
  exact ⟨ρ, h⟩

theorem price_lower (hm : ∀ i, S.m i = 1) (hc : 0 < c) :
    residual c ≤ priceLimit S c := by
  apply le_ciInf
  intro n
  exact (irreducible hc hm n _).symm.trans_le
    ((S.pooledFamily n).le_worstRisk (bounded_regret (utility_continuous c)) _)

def gapLeft (c m : ℝ) := 2 * (1 + c) * m - (c - 1) * (3/2) - |c - 1| / 2

theorem gap_location (c : ℝ) (ν : Population) :
    gap c ν ∈ Icc (gapLeft c (moment 1 ν)) (gapLeft c (moment 1 ν) + |c - 1|) := by
  have hn : 0 ≤ moment 2 ν := integral_nonneg fun x => sq_nonneg x.val
  have hu : moment 2 ν ≤ 1 := by
    have h := integral_mono (power_integrable 2 ν) (integrable_const 1) (fun x =>
      show power 2 x ≤ 1 by
        rw [power, ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (signal_bound x))
    simpa [moment, populationMean] using h
  have h : |(c - 1) * (moment 2 ν - 1/2)| ≤ |c - 1| * (1/2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  rw [gap_eq, gapLeft]
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

theorem gap_interval (c : ℝ) (μ : Population) :
    ∃ l, ∀ ν, moment 1 μ = moment 1 ν → gap c ν ∈ Icc l (l + |c - 1|) := by
  exact ⟨gapLeft c (moment 1 μ), fun ν he => he.symm ▸ gap_location c ν⟩

theorem price_upper (hs : Vanishing S) (hp : Pooled S 1) (c : ℝ) :
    priceLimit S c ≤ |c - 1| / 4 := by
  have ht := quarter_width (Q := S.pooledFamily) (f := fun _ : Unit => moment 1)
    (utility_continuous c) (fun _ => continuous_moment _) (fun _ => hp.estimable hs one_pos)
    (abs_nonneg (c - 1)) fun μ => by
      obtain ⟨l, hl⟩ := gap_interval c μ
      exact ⟨l, fun ν he => hl ν (he ())⟩
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := (ht ε hε).exists
  exact (limitingRisk_le S.pooledFamily (bounded_regret (utility_continuous c)) n).trans
    (ciSup_le fun ρ => hn (ρ : Measure Population) inferInstance)

/-- Take the large sample limit first, then let the cost approach
symmetry from either side. -/
theorem price_slope (hs : Vanishing S) (hm : ∀ i, S.m i = 1) (hp : Pooled S 1) :
    Tendsto (fun c => priceLimit S c / |c - 1|) (𝓝[≠] (1 : ℝ)) (𝓝 (1/4)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' residual_slope tendsto_const_nhds ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with c hc
    exact div_le_div_of_nonneg_right (price_lower hm hc) (abs_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with c hc
  have he : 0 < |c - 1| := abs_pos.mpr (sub_ne_zero.mpr hc)
  exact (div_le_iff₀ he).mpr ((price_upper hs hp c).trans_eq (by ring))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
