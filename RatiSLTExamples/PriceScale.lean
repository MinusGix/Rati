/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.CappedRates
import RatiSLT.RelevantScale
import RatiSLTExamples.RarePrediction

/-! # A relative scale for learning at all positive prices

Normalize by the exact no-data risk. Only the price difference
from its reciprocal multiplies the second moment's uncertainty.
At equal prices the second term vanishes.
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

def spreadPenalty (c : ℝ) := |c - c⁻¹| / 4

def priceRate (c a b : ℝ) := min 1 (a + spreadPenalty c * b)

theorem spreadPenalty_nonneg (c : ℝ) : 0 ≤ spreadPenalty c := by
  unfold spreadPenalty
  positivity

theorem spreadPenalty_mul (hc : 0 < c) : baseline c * spreadPenalty c = |c - 1| := by
  have he : c - c⁻¹ = (c - 1) * ((1 + c) / c) := by field_simp; ring
  rw [spreadPenalty, he, abs_mul, abs_of_pos (by positivity : 0 < (1 + c) / c), baseline]
  field_simp

theorem priceRate_nonneg (c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ priceRate c a b :=
  le_min zero_le_one (add_nonneg ha (mul_nonneg (spreadPenalty_nonneg _) hb))

theorem priceRate_mul (hc : 0 < c) (a b : ℝ) : baseline c * priceRate c a b =
    min (baseline c) (baseline c * a + |c - 1| * b) := by
  rw [priceRate, mul_min_of_nonneg _ _ (baseline_pos hc).le,
    mul_one, mul_add, ← mul_assoc, spreadPenalty_mul hc]

theorem baseline_range (hc : 0 < c) :
    baseline c ≤ 1 + c ∧ 1 + c ≤ baseline c + |c - 1| := by
  have he : 1 + c = baseline c + imbalance c * |c - 1| := by
    rw [baseline_imbalance hc, ← imbalance_mul hc]
    ring
  constructor
  · linarith only [he, mul_nonneg (imbalance_mem hc).1 (abs_nonneg (c - 1))]
  exact he.le.trans (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _)
    (imbalance_mem hc).2.le) _)

theorem priceRate_bounds (hc : 0 < c) (ha : 0 ≤ a) (hb : a ≤ b) :
    baseline c * priceRate c a b ≤ min (baseline c) ((1 + c) * a + |c - 1| * b) ∧
    min (baseline c) ((1 + c) * a + |c - 1| * b) ≤ 2 * (baseline c * priceRate c a b) := by
  rw [priceRate_mul hc]
  have hh := baseline_range hc
  constructor
  · exact min_le_min le_rfl (add_le_add_left (mul_le_mul_of_nonneg_right hh.1 ha) _)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact min_le_min (le_mul_of_one_le_left (baseline_pos hc).le one_le_two)
    (by linarith only [mul_le_mul_of_nonneg_right hh.2 ha,
      mul_le_mul_of_nonneg_left hb (abs_nonneg (c - 1)), mul_nonneg (baseline_pos hc).le ha])

theorem priceRate_theta (ha : A =Θ[atTop] U) (hb : B =Θ[atTop] V)
    (hA : ∀ᶠ i in atTop, 0 ≤ A i) (hB : ∀ᶠ i in atTop, 0 ≤ B i)
    (hU : ∀ᶠ i in atTop, 0 ≤ U i) (hV : ∀ᶠ i in atTop, 0 ≤ V i) (C : ℕ → ℝ) :
    (fun n => priceRate (C n) (A n) (B n)) =Θ[atTop] fun n => priceRate (C n) (U n) (V n) := by
  have hn (n : ℕ) := spreadPenalty_nonneg (C n)
  have ht := theta_add_nonneg ha ((isTheta_refl (fun n => spreadPenalty (C n)) atTop).mul hb)
    hA hU (hB.mono fun i hi => mul_nonneg (hn i) hi) (hV.mono fun i hi => mul_nonneg (hn i) hi)
  exact theta_min_nonneg (isTheta_refl (fun _ => (1 : ℝ)) _) ht
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => zero_le_one)
    ((hA.and hB).mono fun i hi => add_nonneg hi.1 (mul_nonneg (hn i) hi.2))
    ((hU.and hV).mono fun i hi => add_nonneg hi.1 (mul_nonneg (hn i) hi.2))

theorem priceRate_zero_iff (hA : ∀ᶠ i in atTop, 0 ≤ A i) (hB : ∀ᶠ i in atTop, 0 ≤ B i)
    (C : ℕ → ℝ) : Tendsto (fun n => priceRate (C n) (A n) (B n)) atTop (𝓝 0) ↔
      Tendsto A atTop (𝓝 0) ∧ Tendsto (fun n => |C n - (C n)⁻¹| * B n) atTop (𝓝 0) := by
  unfold priceRate
  rw [tendsto_min_zero_iff one_pos, tendsto_sum_zero_iff hA
    (hB.mono fun i hi => mul_nonneg (spreadPenalty_nonneg (C i)) hi)]
  apply and_congr_right'
  constructor
  · intro h
    have he (i) : (4 : ℝ) * (spreadPenalty (C i) * B i) = |C i - (C i)⁻¹| * B i := by
      unfold spreadPenalty
      ring
    simpa only [he, mul_zero] using h.const_mul 4
  intro h
  simpa only [spreadPenalty, div_mul_eq_mul_div, zero_div] using h.div_const 4

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
