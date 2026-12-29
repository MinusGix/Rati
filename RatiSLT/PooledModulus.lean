/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelRisk
import RatiSLT.PooledPosterior
import RatiSLT.PopulationScalar
import RatiSLT.MeanPrecision

/-! # Finite-sample decision precision from retained records

Each independent observation is a person's entire record. The
number of people, record length and mismatch may all change. Use
the law of one record per period, without listing whole histories.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}

local instance : Nonempty Population := ⟨neutral⟩

abbrev Schedule.people (S : Schedule) (n : ℕ) (i : Fin n) := S.N i.val

abbrev Schedule.person (S : Schedule) (n : ℕ) (i : Fin n) :=
  (records (S.m i) (S.d i)).population

def Schedule.contrast (S : Schedule) (n : ℕ) :=
  separation (S.people n) (S.person n)

def Schedule.modulus (S : Schedule) (n : ℕ) :=
  Panels.modulus (S.people n) (S.person n)

theorem Schedule.contrast_eq (S : Schedule) (n : ℕ) (μ ν : Population) :
    S.contrast n μ ν = ∑ i : Fin n, (S.N i : ℝ) *
      ((records (S.m i) (S.d i)).population μ).triangular
        ((records (S.m i) (S.d i)).population ν) :=
  separation_sum (S.people n) (S.person n) _ _

theorem Schedule.pooled_joint (S : Schedule) (n : ℕ) :
    S.pooled n = Panels.joint (S.people n) (S.person n) := rfl

theorem Schedule.person_continuous (S : Schedule) (n : ℕ) :
    ContinuousLaws (S.person n) :=
  fun _ _ => continuous_record _ _ _

theorem Schedule.person_affine (S : Schedule) (n : ℕ) :
    AffineLaws (mixtures Signal) (S.person n) :=
  fun i w => affine_mean (f := fun x => (records (S.m i) (S.d i)).law x w)
    fun μ => (records (S.m i) (S.d i)).integrable (μ : Measure Signal) w

theorem Schedule.modulus_attained (S : Schedule) (n : ℕ) (hg : Continuous g) :
    ∃ μ ν, S.contrast n μ ν ≤ 1 ∧ S.modulus n g = g μ - g ν :=
  Panels.modulus_attained _ (S.person_continuous n) hg

theorem Schedule.modulus_nonneg (S : Schedule) (n : ℕ) (hg : Continuous g) :
    0 ≤ S.modulus n g :=
  Panels.modulus_nonneg _ (S.person_continuous n) hg

theorem Schedule.modulus_le_iff (S : Schedule) (n : ℕ) (hg : Continuous g) :
    S.modulus n g ≤ r ↔ ∀ μ ν, S.contrast n μ ν ≤ 1 → |g μ - g ν| ≤ r :=
  Panels.modulus_le_iff (S.person_continuous n) hg

theorem Schedule.modulus_mse (S : Schedule) (n : ℕ)
    (hg : Continuous g) (ha : (mixtures Signal).Affine g) :
    S.modulus n g ^ 2 / 8 ≤ minimaxMSE (S.pooled n) g ∧
    minimaxMSE (S.pooled n) g ≤ S.modulus n g ^ 2 / 2 :=
  ⟨mse_lower (S.people n) (S.person_continuous n) hg,
    mse_upper (S.people n) (S.person_continuous n) (S.person_affine n) hg ha⟩

theorem Schedule.modulus_prior (S : Schedule) (n : ℕ)
    (hg : Continuous g) (ha : (mixtures Signal).Affine g) :
    (∃ z : Bool → Population, ∀ f, S.modulus n g ^ 2 / 8 ≤
      (S.pooledFamily n).squareLoss (listPrior z : Measure Population) g f) ∧
    ∀ π : Measure Population, IsProbabilityMeasure π →
      (S.pooledFamily n).bayesLoss π g ≤ S.modulus n g ^ 2 / 2 :=
  ⟨panel_prior_lower (P := S.pooledFamily n) (S.pooled_joint n) (S.person_continuous n) hg,
    fun π _ => panel_bayes_upper (P := S.pooledFamily n) (S.pooled_joint n)
      (S.person_continuous n) (S.person_affine n) hg ha π⟩

theorem Schedule.modulus_estimate (S : Schedule) (n : ℕ)
    (hg : Continuous g) (ha : (mixtures Signal).Affine g) :
    ∃ z : S.Retained n → ℝ,
      ∀ μ, (S.pooled n μ).expect (fun w => |z w - g μ|) ≤ S.modulus n g :=
  absolute_error (S.people n) (S.person_continuous n) (S.person_affine n) hg ha

theorem Schedule.modulus_mean (S : Schedule) :
    MeanPrecision S (fun n => S.modulus n (moment 1)) := by
  refine ⟨1, one_pos, .of_forall fun n => ?_⟩
  rw [one_mul]
  exact S.modulus_estimate n (continuous_moment _) (affine_mean (power_integrable 1))

end Rati.SLT.DiscountProbe.FreshPanel
