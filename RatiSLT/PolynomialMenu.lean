/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PolynomialScale
import RatiSLT.MovingMenu

/-! # Polynomial scales for a finite action menu

Compare the weighted coefficient sums only for differences
between essential actions. The lower estimate for this menu
modulus applies to every design.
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

/-- Only payoff differences between essential actions need a
common degree bound. A polynomial shared by all actions and the
payoffs of redundant actions may have unbounded degree. -/
def MenuDegree (v : B → Polynomial ℝ) (d : ℕ) : Prop :=
  ∀ a, Essential (polynomialUtility v) a → ∀ b, Essential (polynomialUtility v) b →
    (v a - v b).natDegree ≤ d

omit [Fintype B] [Nonempty B] in
theorem menuDegree_of_bound (h : ∀ a, (v a).natDegree ≤ d) : MenuDegree v d :=
  fun a _ b _ => (Polynomial.natDegree_sub_le _ _).trans (max_le (h a) (h b))

def Schedule.polynomialMenu (S : Schedule) (d n : ℕ) (v : B → Polynomial ℝ) := by
  classical
  exact finMax fun ab : B × B =>
    if Essential (polynomialUtility v) ab.1 ∧ Essential (polynomialUtility v) ab.2 then
      S.polynomialScale d n (v ab.1 - v ab.2) else 0

theorem Schedule.polynomialMenu_nonneg (S : Schedule) (d n : ℕ) (v : B → Polynomial ℝ) :
    0 ≤ S.polynomialMenu d n v := by
  obtain ⟨a⟩ := ‹Nonempty B›
  unfold polynomialMenu
  apply le_trans _ (le_finMax _ (a, a))
  split
  · exact S.polynomialScale_nonneg _ _ _
  exact le_rfl

omit [Fintype B] [Nonempty B] in
theorem polynomial_payoff_gap (v : B → Polynomial ℝ) (a b : B) :
    payoffGap (polynomialUtility v) a b = polynomialAverage (v a - v b) :=
  (polynomialAverage_sub _ _).symm

theorem polynomial_menu_floor (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ (S : Schedule) n (v : B → Polynomial ℝ), MenuDegree v d →
      S.polynomialMenu d n v ≤ C * S.menu n (polynomialUtility v) := by
  obtain ⟨C, hC, hl⟩ := polynomial_floor d
  refine ⟨C, hC, fun S n v hv => ?_⟩
  unfold Schedule.polynomialMenu Schedule.menu menuModulus
  rw [← finMax_mul_nonneg hC.le]
  apply finMax_mono
  rintro ⟨a, b⟩
  dsimp only
  split
  · rename_i hh
    rw [polynomial_payoff_gap]
    exact hl S n _ (hv a hh.1 b hh.2)
  rw [mul_zero]

theorem PreciseThrough.menu_upper (h : PreciseThrough S d) :
    ∃ C > (0 : ℝ), ∀ n (v : B → Polynomial ℝ), MenuDegree v d →
      S.menu n (polynomialUtility v) ≤ C * S.polynomialMenu d n v := by
  obtain ⟨C, hC, hu⟩ := h.upper
  refine ⟨C, hC, fun n v hv => ?_⟩
  unfold Schedule.polynomialMenu Schedule.menu menuModulus
  rw [← finMax_mul_nonneg hC.le]
  apply finMax_mono
  rintro ⟨a, b⟩
  dsimp only
  split
  · rename_i hh
    rw [polynomial_payoff_gap]
    exact hu n _ (hv a hh.1 b hh.2)
  rw [mul_zero]

theorem PreciseThrough.menu_rate (h : PreciseThrough S d)
    (hv : ∀ᶠ n in atTop, MenuDegree (V n) d) :
    (fun n => S.menu n (polynomialUtility (V n))) =Θ[atTop]
      fun n => S.polynomialMenu d n (V n) := by
  obtain ⟨C, _, hu⟩ := h.menu_upper (B := B)
  obtain ⟨K, _, hl⟩ := polynomial_menu_floor (B := B) d
  exact theta_bounds (a := C) (b := K)
    (.of_forall fun n => menu_nonneg _ (S.person_continuous n)
      (u := polynomialUtility (V n)) (fun _ => polynomialAverage_continuous _))
    (.of_forall fun n => S.polynomialMenu_nonneg _ _ _)
    (hv.mono fun n hn => ⟨hu n _ hn, hl S n _ hn⟩)

theorem PreciseThrough.moving_regret (h : PreciseThrough S d)
    (hv : ∀ᶠ n in atTop, MenuDegree (V n) d)
    (ht : ∀ᶠ n in atTop, StableFraction (mixtures Signal) (polynomialUtility (V n)) t) :
    (fun n => S.regretRisk n (polynomialUtility (V n))) =Θ[atTop]
      fun n => S.polynomialMenu d n (V n) :=
  (S.moving_menu_rate (U := fun n => polynomialUtility (V n))
    (fun _ _ => polynomialAverage_continuous _) (fun _ _ => polynomialAverage_affine _) ht).trans
    (h.menu_rate hv)

theorem PreciseThrough.fixed_regret (h : PreciseThrough S d) (hv : MenuDegree v d) :
    (fun n => S.regretRisk n (polynomialUtility v)) =Θ[atTop]
      fun n => S.polynomialMenu d n v :=
  (S.menu_rate (u := polynomialUtility v) (fun _ => polynomialAverage_continuous _)
    (fun _ => polynomialAverage_affine _)).trans
    (h.menu_rate (V := fun _ => v) (.of_forall fun _ => hv))

end Rati.SLT.DiscountProbe.FreshPanel
