/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.FiniteRates
import RatiSLT.PolynomialMenu

/-! # Reading polynomial rates from an explicit moment profile

A finite sum of nonnegative errors allows replacement of each
rate by any comparable sequence. This works even if the active
terms and essential actions change with the horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Asymptotics Rati.Math
local instance : Nonempty Population := ⟨neutral⟩
variable {B : Type*} [Fintype B] [Nonempty B] {t : ℝ}
variable {d : ℕ} {v : B → Polynomial ℝ} {V : ℕ → B → Polynomial ℝ}
variable {τ : ℕ → ℕ → ℝ} {P : ℕ → Polynomial ℝ}

/-- The scale of an average given explicit rates for the different
moment orders. The first argument of τ is the order, the second
is the horizon. -/
def weightedCoefficients (τ : ℕ → ℕ → ℝ) (d n : ℕ) (p : Polynomial ℝ) :=
  ∑ i : Fin d, |p.coeff (i.val + 1)| * τ (i.val + 1) n

theorem weightedCoefficients_nonneg (ht : ∀ k n, 0 ≤ τ k n) (d n : ℕ) (p : Polynomial ℝ) :
    0 ≤ weightedCoefficients τ d n p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (ht _ _)

theorem Schedule.coefficient_rate (ht : ∀ k n, 0 ≤ τ k n)
    (hr : ∀ k, 0 < k → k ≤ d → S.orderScale k =Θ[atTop] τ k) (P : ℕ → Polynomial ℝ) :
    (fun n => S.polynomialScale d n (P n)) =Θ[atTop]
      fun n => weightedCoefficients τ d n (P n) := by
  unfold Schedule.polynomialScale weightedCoefficients
  refine theta_sum_nonneg _ (fun i => ?_) ?_ ?_
  · exact (isTheta_refl (fun n => |(P n).coeff (i.val + 1)|) atTop).mul
      (hr _ (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt))
  · exact fun n i => mul_nonneg (abs_nonneg _) (S.orderScale_pos _ _).le
  exact fun n i => mul_nonneg (abs_nonneg _) (ht _ _)

def weightedMenu (τ : ℕ → ℕ → ℝ) (d n : ℕ) (v : B → Polynomial ℝ) := by
  classical
  exact finMax fun ab : B × B =>
    if Essential (polynomialUtility v) ab.1 ∧ Essential (polynomialUtility v) ab.2 then
      weightedCoefficients τ d n (v ab.1 - v ab.2) else 0

theorem Schedule.weighted_menu_rate (ht : ∀ k n, 0 ≤ τ k n)
    (hr : ∀ k, 0 < k → k ≤ d → S.orderScale k =Θ[atTop] τ k)
    (V : ℕ → B → Polynomial ℝ) :
    (fun n => S.polynomialMenu d n (V n)) =Θ[atTop]
      fun n => weightedMenu τ d n (V n) := by
  classical
  unfold Schedule.polynomialMenu weightedMenu
  apply theta_max_nonneg
  · rintro ⟨a, b⟩
    let w (n) : ℝ := if Essential (polynomialUtility (V n)) a ∧
        Essential (polynomialUtility (V n)) b then 1 else 0
    simpa only [w, ite_mul, one_mul, zero_mul] using
      (isTheta_refl w atTop).mul (Schedule.coefficient_rate ht hr (fun n => V n a - V n b))
  · intro n ab
    split
    · exact S.polynomialScale_nonneg _ _ _
    exact le_rfl
  intro n ab
  split
  · exact weightedCoefficients_nonneg ht _ _ _
  exact le_rfl

end Rati.SLT.DiscountProbe.FreshPanel
