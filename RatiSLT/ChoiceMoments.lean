/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchChoices
import RatiSLT.PooledPolynomial

/-!
# Reading the same payoff criterion from different records

Retained records with a moment characterization, raw or encoded,
and fresh surveys with arbitrary feedback admit the same criterion
once the set of available orders is specified. The number of prepared
questions for a fresh survey is an additional condition.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, LawFamily Population (A n)}
    {I B : Type*} {J : ℕ → Prop} {u : I → Population → B → ℝ}

theorem FromMoments.profile_iff :
    FromMoments J (gapProfile u) ↔
      ∀ i a, Essential (u i) a → ∀ b, Essential (u i) b →
        FromMoments J (fun μ => u i μ a - u i μ b) :=
  ⟨fun h i a ha b hb μ ν he => gapProfile_eq.mp (h μ ν he) i a ha b hb,
    fun h μ ν he => gapProfile_eq.mpr fun i a ha b hb => h i a ha b hb μ ν he⟩

variable [Fintype B] [Nonempty B]

theorem ActionArchive.profile_iff (hc : ActionArchive P J)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures Signal).Affine (fun μ => u i μ a)) :
    (∀ i, ∃ R, ActsUniformly (fun n => (P n).law) (actionRegret (u i)) R) ↔
      FromMoments J (gapProfile u) := by
  rw [FromMoments.profile_iff]
  exact forall_congr' fun i => (hc.regret_iff (hu i) (ha i)).trans
    (forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun b =>
      imp_congr_right fun _ => hc.moments.estimable_iff ((hu i a).sub (hu i b)))

omit [Fintype B] [Nonempty B] in
theorem polynomial_profile (lower : ∀ {i j}, J i → j ≤ i → width j = width i → J j)
    (v : I → B → Polynomial ℝ) :
    FromMoments J (gapProfile fun i => polynomialUtility (v i)) ↔
      ∀ i k, RelevantDegree (v i) k → J k := by
  rw [FromMoments.profile_iff]
  have he (i a b) : (fun μ => polynomialUtility (v i) μ a - polynomialUtility (v i) μ b) =
      polynomialAverage (v i a - v i b) := (polynomialAverage_sub _ _).symm
  simp_rw [he, polynomial_from_parity lower, Polynomial.coeff_sub, sub_ne_zero]
  constructor
  · rintro h i k ⟨hk, a, ha, b, hb, he⟩
    exact h i a ha b hb k hk he
  exact fun h i a ha b hb k hk he => h i k ⟨hk, a, ha, b, hb, he⟩

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {L : Links S Y} {k : ℕ}

theorem prepared_polynomial_iff [NeZero k] (hs : Vanishing S) (v : I → B → Polynomial ℝ) :
    PreparedActions L S.individual (fun _ => Fin k) (fun i => polynomialUtility (v i)) ↔
      (∀ i j, RelevantDegree (v i) j → LinkAvailable S L j) ∧
      FromMeans k (gapProfile fun i => polynomialUtility (v i)) := by
  rw [constant_actions_iff (u := fun i => polynomialUtility (v i)) hs
      (fun _ _ => polynomialAverage_continuous _)
      (fun _ _ => polynomialAverage_affine _),
    polynomial_profile (J := LinkAvailable S L) (fun h hj _ => h.lower hj)]

end Rati.SLT.DiscountProbe.FreshPanel
