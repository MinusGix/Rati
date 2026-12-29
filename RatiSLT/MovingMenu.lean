/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.NonnegativeRates
import RatiSLT.PooledMenu

/-! # Regret for a changing finite menu

Uniform stability of the optimality regions is sufficient to
compare worst Bayes regret with the largest relevant payoff gap.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Asymptotics Rati.Math
local instance : Nonempty Population := ⟨neutral⟩
variable {B : Type*} [Fintype B] [Nonempty B] {t : ℝ}

/-- Allow the utilities and even the set of essential actions
to change with the horizon. The same positive mixing fraction
must work eventually for all essential actions. -/
theorem Schedule.moving_menu_rate (S : Schedule) {U : ℕ → Population → B → ℝ}
    (hu : ∀ n a, Continuous (fun μ => U n μ a))
    (hm : ∀ n a, (mixtures Signal).Affine (fun μ => U n μ a))
    (ht : ∀ᶠ n in atTop, StableFraction (mixtures Signal) (U n) t) :
    (fun n => S.regretRisk n (U n)) =Θ[atTop] fun n => S.menu n (U n) := by
  obtain ⟨n, hn⟩ := ht.exists
  have hp := hn.1.1
  have h₁ (i) : 0 ≤ S.menu i (U i) := menu_nonneg _ (S.person_continuous i) (hu i)
  have h₂ (i) : 0 ≤ S.regretRisk i (U i) :=
    ((S.pooledFamily i).optimalRisk_nonneg (bounded_regret (hu i)) (Measure.dirac neutral)).trans
      ((S.pooledFamily i).le_worstRisk (bounded_regret (hu i)) _)
  apply theta_bounds (a := Real.sqrt (Fintype.card B)) (b := 16 * (Fintype.card B : ℝ) / t)
    (.of_forall h₂) (.of_forall h₁)
  filter_upwards [ht] with i hi
  obtain ⟨hl, hh⟩ := S.menu_bounds i (hu i) (hm i) hi
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ t]
  exact ⟨hh, hl⟩

end Rati.SLT.DiscountProbe.FreshPanel
