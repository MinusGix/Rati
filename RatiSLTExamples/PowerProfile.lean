/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SlowestMoment
import RatiSLT.PolynomialProfile
import RatiSLTExamples.PowerRates

/-! # Polynomial payoffs for new people arriving at a power-law rate

Assume every panel has the same short measurements available.
An order without the requisite record length contributes constant
uncertainty. Others use the polynomial, logarithmic or bounded regime.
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
variable {α β : ℝ} {m k : ℕ}

/-- All records allow the same set of short measurements.
Lengths may still vary when all records have at least two actions. -/
def SameWidths (S : Schedule) (m : ℕ) : Prop :=
  ∀ i, min (S.m i) 2 = min m 2

theorem SameWidths.iff (h : SameWidths S m) (k i : ℕ) :
    width k ≤ S.m i ↔ width k ≤ m := by
  have ht := width_le_two k
  have he := congrArg (fun z => width k ≤ z) (h i)
  simpa only [le_min_iff, ht, and_true, eq_iff_iff] using he

theorem SameWidths.hidden (h : SameWidths S m) (hk : m < width k) :
    ∀ i, S.m i < width k :=
  fun i => lt_of_not_ge fun hi => hk.not_ge ((h.iff k i).mp hi)

def powerProfile (m : ℕ) (α β : ℝ) (k n : ℕ) :=
  if width k ≤ m then precisionRate (1 + β - 2 * α * k) n else 1

theorem powerProfile_nonneg (m : ℕ) (α β : ℝ) (k n : ℕ) : 0 ≤ powerProfile m α β k n := by
  unfold powerProfile
  split
  · exact precisionRate_nonneg _ _
  exact zero_le_one

theorem PowerPanels.profile (h : PowerPanels S α β) (hm : SameWidths S m) (k : ℕ) :
    S.orderScale k =Θ[atTop] powerProfile m α β k := by
  unfold powerProfile
  by_cases hk : width k ≤ m
  · simp only [ite_eq_left hk]
    exact h.scale_rate fun i => (hm.iff k i).mpr hk
  have he : S.orderScale k = fun _ => 1 := funext (S.orderScale_hidden (hm.hidden
    (lt_of_not_ge hk)))
  rw [he]
  simp only [ite_eq_right hk]
  exact isTheta_refl _ _

theorem PowerPanels.precise_through (h : PowerPanels S α β)
    (hm : SameWidths S m) (d : ℕ) : PreciseThrough S d := by
  intro k hk _
  by_cases hw : width k ≤ m
  · exact h.precision hk fun i => (hm.iff k i).mpr hw
  exact ⟨2, by norm_num, fun n => by
    rw [S.orderScale_hidden (hm.hidden (lt_of_not_ge hw)), mul_one]
    exact moment_ceiling _ _ _⟩

theorem PowerPanels.polynomial_mse (h : PowerPanels S α β) (hm : SameWidths S m)
    (hp : ∀ᶠ n in atTop, (P n).natDegree ≤ d) :
    (fun n => minimaxMSE (S.pooled n) (polynomialAverage (P n))) =Θ[atTop]
      fun n => weightedCoefficients (powerProfile m α β) d n (P n) ^ 2 :=
  ((h.precise_through hm d).mse_rate hp).trans
    ((Schedule.coefficient_rate (d := d) (powerProfile_nonneg _ _ _)
      (fun k _ _ => h.profile hm k) P).pow 2)

theorem PowerPanels.menu_regret (h : PowerPanels S α β) (hm : SameWidths S m)
    (hv : ∀ᶠ n in atTop, MenuDegree (V n) d)
    (ht : ∀ᶠ n in atTop, StableFraction (mixtures Signal) (polynomialUtility (V n)) t) :
    (fun n => S.regretRisk n (polynomialUtility (V n))) =Θ[atTop]
      fun n => weightedMenu (powerProfile m α β) d n (V n) :=
  ((h.precise_through hm d).moving_regret hv ht).trans
    (Schedule.weighted_menu_rate (powerProfile_nonneg _ _ _) (fun k _ _ => h.profile hm k) V)

end Rati.SLT.DiscountProbe.FreshPanel
