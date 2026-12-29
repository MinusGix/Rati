/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.ChebyshevApproximation
import RatiSLT.MomentRadius

/-! # Moment uncertainty is uniform polynomial approximation error

The radius for the population average of a continuous score equals
the infimum of its uniform approximation errors by polynomials of
degree below k. A polynomial of degree k gives an explicit answer
by the leading coefficient inequality for Chebyshev polynomials.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Signal → ℝ}
open Experiments
variable {R b : ℝ}
open Polynomial
variable {P Q : ℝ[X]} {f : Signal → ℝ}

/-- The positive cutoff matters since constants are always placed
in the class of lower powers. -/
theorem Below.polynomial (h : Below k f) (hk : 0 < k) :
    ∃ Q : ℝ[X], Q.degree < k ∧ ∀ x : Signal, f x = Q.eval x.val := by
  obtain ⟨a, c, hf⟩ := h
  refine ⟨(∑ j : Fin k, C (a j) * X ^ j.val) + C c, ?_, fun x => ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    have hn : m ≠ 0 := (hk.trans_le hm).ne'
    rw [coeff_add, finsetSum_coeff, coeff_C, ite_eq_right hn, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right (ne_of_gt (j.isLt.trans_le hm))]
  rw [hf, eval_add, eval_C, eval_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    simp only [power, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_comm _ _

theorem below_polynomial (hk : 0 < k) (h : Q.degree < k) :
    Below k (fun x => Q.eval x.val) := by
  have hd : Q.natDegree < k := by
    by_cases hz : Q = 0
    · simpa [hz] using hk
    exact (natDegree_lt_iff_degree_lt hz).mpr h
  refine ⟨fun j => Q.coeff j.val, 0, fun x => ?_⟩
  dsimp only
  rw [add_zero, eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem approximation_of_radius_lt (hk : 0 < k) (hf : Continuous f)
    (hr : decisionRadius k (populationMean f) < R) :
    ∃ Q : ℝ[X], Q.degree < k ∧ ∀ x : Signal, |f x - Q.eval x.val| < R := by
  have hg := continuous_populationMean hf
  have hu := (decisionRadius_le_iff hg).mp (le_refl (decisionRadius k (populationMean f)))
  obtain ⟨q, hq, he⟩ := below_approximation (k := k) hf
    ((decisionRadius_nonneg _ hg).trans_lt hr) (by
      intro μ ν ha
      rw [← Real.dist_eq]
      exact (hu μ ν ha).trans_lt (by linarith))
  obtain ⟨Q, hd, hQ⟩ := hq.polynomial hk
  exact ⟨Q, hd, fun x => by rw [← hQ]; exact he x⟩

/-- Allowing a nonlinear decision rule for a population average
cannot improve on uniform approximation of the underlying score
by a polynomial of degree below k. -/
theorem mean_radius_glb (hk : 0 < k) (hf : Continuous f) :
    IsGLB {r | ∃ Q : ℝ[X], Q.degree < k ∧ ∀ x : Signal, |f x - Q.eval x.val| ≤ r}
      (decisionRadius k (populationMean f)) := by
  constructor
  · rintro _ ⟨_, hd, he⟩
    exact mean_radius_le hf (below_polynomial hk hd) he
  intro r h
  rw [← forall_gt_iff_le]
  intro b hb
  obtain ⟨c, hc, hc'⟩ := exists_between hb
  obtain ⟨Q, hd, he⟩ := approximation_of_radius_lt hk hf hc
  exact (h (show c ∈ {t | ∃ Q : ℝ[X], Q.degree < k ∧ ∀ x : Signal, |f x - Q.eval x.val| ≤ t}
    from ⟨Q, hd, fun x => (he x).le⟩)).trans_lt hc'

theorem polynomial_radius (hk : 0 < k) (hp : P.degree ≤ k) :
    decisionRadius k (populationMean (fun x => P.eval x.val)) =
      |P.coeff k| / 2 ^ (k - 1) := by
  have hf : Continuous fun x : Signal => P.eval x.val := P.continuous.comp continuous_subtype_val
  obtain ⟨Q, hd, hb⟩ := Math.chebyshev_upper hp
  refine le_antisymm (mean_radius_le hf (below_polynomial hk hd) fun x => hb _ x.property) ?_
  rw [← forall_gt_iff_le]
  intro b hb
  obtain ⟨c, hc, hc'⟩ := exists_between hb
  obtain ⟨q, hq, he⟩ := approximation_of_radius_lt hk hf hc
  exact (Math.chebyshev_lower hp hq
    ((decisionRadius_nonneg _ (continuous_populationMean hf)).trans_lt hc)
    (fun x hx => (he ⟨x, hx⟩).le)).trans_lt hc'

theorem moment_radius (hk : 0 < k) :
    decisionRadius k (moment k) = 1 / 2 ^ (k - 1) := by
  change decisionRadius k (populationMean (fun x => x.val ^ k)) = _
  simpa only [eval_pow, eval_X, coeff_X_pow, ite_true, abs_one] using
    polynomial_radius hk (degree_X_pow (R := ℝ) k).le

end Rati.SLT.DiscountProbe.FreshPanel
