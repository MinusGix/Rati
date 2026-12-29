/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BalancedRisk
import RatiSLT.PooledThreshold

/-!
# Arbitrary binary menus from retained observations

The payoff functions can change with the horizon without a common
stability condition. All information costs are computed from the
record laws of single people.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open Panels Asymptotics

local instance : Nonempty Population := ⟨neutral⟩

variable {u : Population → Bool → ℝ} {g : Population → ℝ} {r : ℝ}

def Schedule.balancedMargin (S : Schedule) (n : ℕ) :=
  Panels.balancedMargin (S.people n) (S.person n)

theorem Schedule.balanced_le_iff (S : Schedule) (n : ℕ) (hg : Continuous g) :
    S.balancedMargin n g ≤ r ↔ 0 ≤ r ∧
      ∀ μ ν, S.contrast n μ ν ≤ 2 → g μ = -g ν → g μ ≤ r :=
  Panels.balanced_le_iff (S.person_continuous n) hg

theorem Schedule.compare_margins (S : Schedule) (n : ℕ)
    (hg : Continuous g) (hm : (mixtures Signal).Affine g) :
    S.crossing n g ≤ S.balancedMargin n g ∧ S.balancedMargin n g ≤ √2 * S.crossing n g :=
  ⟨opposition_le_balanced _ (S.person_continuous n) (S.person_affine n) hg hm,
    balanced_le_opposition _ (S.person_continuous n) (S.person_affine n) hg hm⟩

theorem Schedule.balanced_bounds (S : Schedule) (n : ℕ)
    (hg : Continuous (payoffGap u true false))
    (hm : (mixtures Signal).Affine (payoffGap u true false)) :
    S.balancedMargin n (payoffGap u true false) / 8 ≤ S.regretRisk n u ∧
      S.regretRisk n u ≤ S.balancedMargin n (payoffGap u true false) :=
  LawFamily.balanced_bounds (P := S.pooledFamily n) (S.pooled_joint n)
    (S.person_continuous n) (S.person_affine n) hg hm

theorem Schedule.balanced_comparison (S : Schedule) (n : ℕ)
    (hg : Continuous (payoffGap u true false))
    (hm : (mixtures Signal).Affine (payoffGap u true false)) :
    ∃ z : Bool → Population, ∀ prior : Measure Population, IsProbabilityMeasure prior →
      (S.pooledFamily n).optimalRisk prior (actionRegret u) ≤
        8 * (S.pooledFamily n).optimalRisk (listPrior z : Measure Population) (actionRegret u) :=
  LawFamily.balanced_comparison (P := S.pooledFamily n) (S.pooled_joint n)
    (S.person_continuous n) (S.person_affine n) hg hm

/-- The same absolute constants apply at each horizon for every menu. -/
theorem Schedule.balanced_rate (S : Schedule) {v : ℕ → Population → Bool → ℝ}
    (hg : ∀ n, Continuous (payoffGap (v n) true false))
    (hm : ∀ n, (mixtures Signal).Affine (payoffGap (v n) true false)) :
    (fun n => S.regretRisk n (v n)) =Θ[atTop]
      fun n => S.balancedMargin n (payoffGap (v n) true false) := by
  have h (n) := S.balanced_bounds n (hg n) (hm n)
  have hc (n) : 0 ≤ S.balancedMargin n (payoffGap (v n) true false) :=
    Panels.balanced_nonneg _ (S.person_continuous n) (hg n)
  have hr (n) : 0 ≤ S.regretRisk n (v n) :=
    (div_nonneg (hc n) (by norm_num : (0 : ℝ) ≤ 8)).trans (h n).1
  constructor
  · refine isBigO_iff.mpr ⟨1, .of_forall fun n => ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hc n), abs_of_nonneg (hr n), one_mul]
      using (h n).2
  refine isBigO_iff.mpr ⟨8, .of_forall fun n => ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (hc n), abs_of_nonneg (hr n)]
  linarith only [(h n).1]

end Rati.SLT.DiscountProbe.FreshPanel
