/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.NonnegativeRates
import RatiSLT.ScaleCoverage

/-! # Precision at an individual moment order

The lower bound needs no design assumptions. Scale coverage
suffices for the upper bound. If the information stays bounded,
the comparison holds automatically with a nonvanishing rate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
open Asymptotics

/-- The schedule attains the lower bound, up to a constant, at
every finite horizon. -/
def OrderPrecision (S : Schedule) (k : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∀ n, S.modulus n (moment k) ≤ C * S.orderScale k n

theorem ScaleCoverage.precision (h : ScaleCoverage S k) (hk : 0 < k) :
    OrderPrecision S k := h.upper hk

theorem moment_ceiling (S : Schedule) (k n : ℕ) : S.modulus n (moment k) ≤ 2 :=
  (S.modulus_le_iff n (continuous_moment _)).mpr fun μ ν _ => moment_gap_le k μ ν

theorem noiseScale_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    noiseScale b ≤ noiseScale a := by
  unfold noiseScale
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt (add_le_add_right hab 1))

theorem OrderPrecision.of_not_pooled (h : ¬ Pooled S k) : OrderPrecision S k := by
  let f (i) := pooledWeight k (S.m i) (S.N i) (S.d i)
  have hf : Summable f := not_not.mp h
  have hn (i) : 0 ≤ f i := pooledWeight_nonneg _ _ _ _
  have hp := noiseScale_pos (show 0 ≤ ∑' i, f i from tsum_nonneg hn)
  refine ⟨2 / noiseScale (∑' i, f i), by positivity, fun n => ?_⟩
  have ht : S.orderBudget k n ≤ ∑' i, f i := hf.sum_le_tsum _ (fun i _ => hn i)
  apply (moment_ceiling S k n).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (noiseScale_antitone (S.orderBudget_nonneg _ _) ht) (by norm_num)

theorem OrderPrecision.rate (h : OrderPrecision S k) (hk : 0 < k) :
    (fun n => S.modulus n (moment k)) =Θ[atTop] S.orderScale k := by
  obtain ⟨c, hc, hl⟩ := moment_floor hk
  obtain ⟨C, _, hu⟩ := h
  have hp (n) := S.modulus_nonneg n (continuous_moment k)
  constructor
  · refine isBigO_iff.mpr ⟨C, .of_forall fun n => ?_⟩
    simpa only [Real.norm_of_nonneg (hp n), Real.norm_of_nonneg (S.orderScale_pos k n).le]
      using hu n
  refine isBigO_iff.mpr ⟨c⁻¹, .of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (hp n), Real.norm_of_nonneg (S.orderScale_pos k n).le,
    le_inv_mul_iff₀ hc]
  exact hl S n

theorem Schedule.mse_rate (S : Schedule) {G : ℕ → Population → ℝ}
    (hg : ∀ n, Continuous (G n)) (hm : ∀ n, (mixtures Signal).Affine (G n)) :
    (fun n => minimaxMSE (S.pooled n) (G n)) =Θ[atTop]
      fun n => S.modulus n (G n) ^ 2 := by
  have hb (n) := S.modulus_mse n (hg n) (hm n)
  apply Rati.Math.theta_bounds (a := 1 / 2) (b := 8)
    (.of_forall fun n => (div_nonneg (sq_nonneg _) (by norm_num)).trans (hb n).1)
    (.of_forall fun _ => sq_nonneg _)
  exact .of_forall fun n => by constructor <;> linarith only [(hb n).1, (hb n).2]

theorem Schedule.moment_mse_rate (S : Schedule) (k : ℕ) :
    (fun n => minimaxMSE (S.pooled n) (moment k)) =Θ[atTop]
      fun n => S.modulus n (moment k) ^ 2 :=
  S.mse_rate (G := fun _ => moment k) (fun _ => continuous_moment _)
    (fun _ => affine_mean (power_integrable _))

end Rati.SLT.DiscountProbe.FreshPanel
