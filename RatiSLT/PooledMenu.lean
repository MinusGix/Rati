/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MenuRisk
import RatiSLT.PooledModulus
import RatiSLT.PooledWorst

/-! # Finite-sample regret for any fixed menu of affine payoffs

The relevant quantity is the maximum of the estimation moduli
for differences between essential actions. Constants depend on
the payoffs but hold uniformly over all retained designs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
variable {B : Type*} [Fintype B] [Nonempty B] {u : Population → B → ℝ} {t : ℝ}

local instance : Nonempty Population := ⟨neutral⟩
open Asymptotics

def Schedule.menu (S : Schedule) (n : ℕ) :=
  Panels.menuModulus (B := B) (S.people n) (S.person n)

def Schedule.regretRisk (S : Schedule) (n : ℕ) (u : Population → B → ℝ) :=
  (S.pooledFamily n).worstRisk (actionRegret u)

theorem Schedule.menu_prior (S : Schedule) (n : ℕ)
    (hu : ∀ a, Continuous (fun μ => u μ a)) (hm : ∀ a, (mixtures Signal).Affine (fun μ => u μ a))
    (ht : StableFraction (mixtures Signal) u t) :
    ∃ z : Bool → Population, ∀ d, t * S.menu n u ≤ 16 * (Fintype.card B : ℝ) *
      (S.pooledFamily n).policyRisk (listPrior z : Measure Population) (actionRegret u) d :=
  menu_prior_lower (P := S.pooledFamily n) (S.pooled_joint n)
    (S.person_continuous n) (S.person_affine n) hu hm ht

theorem Schedule.menu_bounds (S : Schedule) (n : ℕ)
    (hu : ∀ a, Continuous (fun μ => u μ a)) (hm : ∀ a, (mixtures Signal).Affine (fun μ => u μ a))
    (ht : StableFraction (mixtures Signal) u t) :
    t * S.menu n u ≤ 16 * (Fintype.card B : ℝ) * S.regretRisk n u ∧
    S.regretRisk n u ≤ Real.sqrt (Fintype.card B) * S.menu n u :=
  ⟨menu_risk_lower (P := S.pooledFamily n) (S.pooled_joint n)
      (S.person_continuous n) (S.person_affine n) hu hm ht,
    menu_risk_upper (P := S.pooledFamily n) (S.pooled_joint n)
      (S.person_continuous n) (S.person_affine n) hu hm⟩

theorem Schedule.menu_rate (S : Schedule)
    (hu : ∀ a, Continuous (fun μ => u μ a)) (hm : ∀ a, (mixtures Signal).Affine (fun μ => u μ a)) :
    (fun n => S.regretRisk n u) =Θ[atTop] fun n => S.menu n u := by
  obtain ⟨t, ht⟩ := stableFraction_exists hu hm
  have h₁ (n) : 0 ≤ S.menu n u := menu_nonneg _ (S.person_continuous n) hu
  have h₂ (n) : 0 ≤ S.regretRisk n u :=
    ((S.pooledFamily n).optimalRisk_nonneg (bounded_regret hu) (Measure.dirac neutral)).trans
      ((S.pooledFamily n).le_worstRisk (bounded_regret hu) _)
  constructor
  · refine isBigO_iff.mpr ⟨Real.sqrt (Fintype.card B), .of_forall fun n => ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h₁ n), abs_of_nonneg (h₂ n)]
      using (S.menu_bounds n hu hm ht).2
  refine isBigO_iff.mpr ⟨16 * (Fintype.card B : ℝ) / t, .of_forall fun n => ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (h₁ n), abs_of_nonneg (h₂ n)]
  rw [div_mul_eq_mul_div, le_div_iff₀ ht.1.1, mul_comm _ t]
  exact (S.menu_bounds n hu hm ht).1

theorem menu_tends_zero_iff (hs : Vanishing S)
    (hu : ∀ a, Continuous (fun μ => u μ a)) (hm : ∀ a, (mixtures Signal).Affine (fun μ => u μ a)) :
    Tendsto (fun n => S.menu n u) atTop (𝓝 0) ↔
      CommonActionOn S.features (actionRegret u) univ := by
  rw [← (S.menu_rate hu hm).tendsto_zero_iff,
    ← pooled_worst_zero_iff hs (continuous_actionRegret hu) (actionRegret_nonneg u)]
  have h := pooled_worst_limit S (bounded_regret hu)
  exact ⟨tendsto_nhds_unique h, fun he => he ▸ h⟩

end Rati.SLT.DiscountProbe.FreshPanel
