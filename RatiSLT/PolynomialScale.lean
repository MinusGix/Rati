/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PolynomialContrast
import RatiSLT.OrderPrecision

/-! # Rates for moving polynomial averages

For a fixed degree bound the constants are uniform over every
coefficient vector. No lower bound on the size or the rate of
change of any coefficient is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
variable {d k : ℕ} {p : Polynomial ℝ}
open Asymptotics Rati.Math

/-- Omit the constant coefficient, which is known without data.
The sum may contain zero terms, including at the leading degree. -/
def Schedule.polynomialScale (S : Schedule) (d n : ℕ) (p : Polynomial ℝ) :=
  ∑ i : Fin d, |p.coeff (i.val + 1)| * S.orderScale (i.val + 1) n

theorem Schedule.polynomialScale_nonneg (S : Schedule) (d n : ℕ) (p : Polynomial ℝ) :
    0 ≤ S.polynomialScale d n p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (S.orderScale_pos _ _).le

theorem polynomial_floor (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ (S : Schedule) n (p : Polynomial ℝ), p.natDegree ≤ d →
      S.polynomialScale d n p ≤ C * S.modulus n (polynomialAverage p) := by
  choose K hK hl using fun i : Fin d =>
    coefficient_floor (Nat.succ_pos i.val) (Nat.succ_le_of_lt i.isLt)
  have hn : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => (hK i).le
  refine ⟨1 + ∑ i, K i, by positivity, fun S n p hp => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (S.modulus_nonneg n (polynomialAverage_continuous p)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hl i S n p hp

/-- All positive orders through d attain their information bounds. -/
def PreciseThrough (S : Schedule) (d : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ d → OrderPrecision S k

theorem PreciseThrough.upper (h : PreciseThrough S d) :
    ∃ C > (0 : ℝ), ∀ n (p : Polynomial ℝ), p.natDegree ≤ d →
      S.modulus n (polynomialAverage p) ≤ C * S.polynomialScale d n p := by
  choose K hK hu using fun i : Fin d =>
    h _ (Nat.succ_pos i.val) (Nat.succ_le_of_lt i.isLt)
  have hn : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => (hK i).le
  refine ⟨1 + ∑ i, K i, by positivity, fun n p hp => (S.polynomial_ceiling n hp).trans ?_⟩
  rw [Schedule.polynomialScale, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (1 + _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (hu i n).trans
  apply mul_le_mul_of_nonneg_right _ (S.orderScale_pos _ _).le
  exact (Finset.single_le_sum (fun j _ => (hK j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem PreciseThrough.rate (h : PreciseThrough S d) {P : ℕ → Polynomial ℝ}
    (hp : ∀ᶠ n in atTop, (P n).natDegree ≤ d) :
    (fun n => S.modulus n (polynomialAverage (P n))) =Θ[atTop]
      fun n => S.polynomialScale d n (P n) := by
  obtain ⟨K, _, hu⟩ := h.upper
  obtain ⟨L, _, hl⟩ := polynomial_floor d
  exact theta_bounds (a := K) (b := L)
    (.of_forall fun n => S.modulus_nonneg n (polynomialAverage_continuous _))
    (.of_forall fun n => S.polynomialScale_nonneg _ _ _)
    (hp.mono fun n hn => ⟨hu n _ hn, hl S n _ hn⟩)

theorem PreciseThrough.mse_rate (h : PreciseThrough S d) {P : ℕ → Polynomial ℝ}
    (hp : ∀ᶠ n in atTop, (P n).natDegree ≤ d) :
    (fun n => minimaxMSE (S.pooled n) (polynomialAverage (P n))) =Θ[atTop]
      fun n => S.polynomialScale d n (P n) ^ 2 :=
  (S.mse_rate (G := fun n => polynomialAverage (P n))
    (fun _ => polynomialAverage_continuous _) (fun _ => polynomialAverage_affine _)).trans
    ((h.rate hp).pow 2)

end Rati.SLT.DiscountProbe.FreshPanel
