/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerRates
import RatiSLTExamples.PredictionRelative
import RatiSLTExamples.PredictionBounds

/-! # Prediction regret for regularly growing panels

At equal prices only mean uncertainty matters. With at least two
actions per person, the price imbalance multiplies the error in
estimating the second moment. One action leaves this moment hidden.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
open Asymptotics Rati.Math
variable {β : ℝ}

theorem moving_moment_rate (S : Schedule) (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    (fun n => risk S n (C n)) =Θ[atTop] fun n =>
      S.modulus n (moment 1) + |C n - 1| * S.modulus n (moment 2) := by
  apply (uncertainty_rate S hc).trans
  have hp (n) := S.modulus_nonneg n (continuous_moment 1)
  have hs (n) := mul_nonneg (abs_nonneg (C n - 1)) (S.modulus_nonneg n (continuous_moment 2))
  have he (n) (hn : C n ∈ Icc (1 / 2 : ℝ) 2) :
      S.modulus n (moment 1) ≤ 2 * (1 + C n) * S.modulus n (moment 1) :=
    le_mul_of_one_le_left (hp n) (by linarith only [hn.1])
  apply theta_bounds (a := 6) (b := 1)
    (hc.mono fun n hn => add_nonneg ((hp n).trans (he n hn)) (hs n))
    (.of_forall fun n => add_nonneg (hp n) (hs n))
  filter_upwards [hc] with n hn
  constructor <;> linarith only [hs n, he n hn, mul_le_mul_of_nonneg_right hn.2 (hp n)]

theorem power_mean_rate (h : PowerPanels S α β) (hm : ∀ i, 1 ≤ S.m i) :
    (fun n => S.modulus n (moment 1)) =Θ[atTop] precisionRate (1 + β - 2 * α) := by
  simpa only [Nat.cast_one, mul_one] using
    h.moment_rate (k := 1) (by decide) (by rwa [width_odd (by decide : Odd 1)])

theorem power_second_rate (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i) :
    (fun n => S.modulus n (moment 2)) =Θ[atTop] precisionRate (1 + β - 4 * α) := by
  have he : 2 * α * (2 : ℕ) = 4 * α := by push_cast; ring
  simpa only [he] using
    h.moment_rate (k := 2) (by decide) (by rwa [width_even (by decide : Even 2)])

theorem power_prediction (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    (fun n => risk S n (C n)) =Θ[atTop] fun n =>
      precisionRate (1 + β - 2 * α) n + |C n - 1| * precisionRate (1 + β - 4 * α) n := by
  apply (moving_moment_rate S hc).trans
  exact theta_add_nonneg (power_mean_rate h (fun i => le_trans (by decide) (hm i)))
    ((isTheta_refl (fun n => |C n - 1|) atTop).mul (power_second_rate h hm))
    (.of_forall fun n => S.modulus_nonneg n (continuous_moment _))
    (.of_forall (precisionRate_nonneg _))
    (.of_forall fun n => mul_nonneg (abs_nonneg _) (S.modulus_nonneg n (continuous_moment _)))
    (.of_forall fun n => mul_nonneg (abs_nonneg _) (precisionRate_nonneg _ n))

theorem power_one (h : PowerPanels S α β) (hm : ∀ i, S.m i = 1)
    (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    (fun n => risk S n (C n)) =Θ[atTop]
      fun n => |C n - 1| + precisionRate (1 + β - 2 * α) n :=
  (single_rate hm hc).trans (theta_add_nonneg
    (isTheta_refl (fun n => |C n - 1|) atTop) (power_mean_rate h (fun i => (hm i).ge))
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun n => S.modulus_nonneg n (continuous_moment _))
    (.of_forall (precisionRate_nonneg _)))

theorem power_one_relative (h : PowerPanels S α β) (hm : ∀ i, S.m i = 1)
    (hc : ∀ᶠ n in atTop, 0 < C n) :
    (fun n => relative S n (C n)) =Θ[atTop]
      fun n => imbalance (C n) + precisionRate (1 + β - 2 * α) n :=
  (single_relative_rate hm hc).trans (theta_add_nonneg
    (isTheta_refl (fun n => imbalance (C n)) atTop) (power_mean_rate h (fun i => (hm i).ge))
    (hc.mono fun _ hn => (imbalance_mem hn).1) (hc.mono fun _ hn => (imbalance_mem hn).1)
    (.of_forall fun n => S.modulus_nonneg n (continuous_moment _))
    (.of_forall (precisionRate_nonneg _)))

theorem power_one_slope (h : PowerPanels S α β) (hm : ∀ i, S.m i = 1)
    (hc : Tendsto C atTop (𝓝[≠] 1))
    (ht : Tendsto (fun n => precisionRate (1 + β - 2 * α) n / |C n - 1|) atTop (𝓝 0)) :
    Tendsto (fun n => risk S n (C n) / |C n - 1|) atTop (𝓝 (1 / 4)) :=
  slope_from_modulus hm hc (((power_mean_rate h (fun i => (hm i).ge)).div
    (isTheta_refl (fun n => |C n - 1|) atTop)).tendsto_zero_iff.mpr ht)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
