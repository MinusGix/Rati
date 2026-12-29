/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledUtility

/-! # Reading the decision criterion from polynomial coefficients

A positive degree matters if some two essential actions have
different coefficients at that degree. Every such degree must
be pooled. Neither a term shared by all actions nor a payoff
appearing only in redundant actions imposes a requirement.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}
variable {g : Population → ℝ} {π : Measure Population} [IsProbabilityMeasure π]
variable {B : Type*} [Fintype B] [Nonempty B] {L : Population → B → ℝ}
variable {p : Polynomial ℝ}

def polynomialAverage (p : Polynomial ℝ) := populationMean (fun x : Signal => p.eval x.val)

theorem polynomialAverage_continuous (p : Polynomial ℝ) : Continuous (polynomialAverage p) :=
  continuous_populationMean (p.continuous.comp continuous_subtype_val)

theorem polynomialAverage_affine (p : Polynomial ℝ) :
    (mixtures Signal).Affine (polynomialAverage p) :=
  affine_mean fun _ =>
    (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem polynomialAverage_sub (p q : Polynomial ℝ) :
    polynomialAverage (p - q) = fun μ => polynomialAverage p μ - polynomialAverage q μ := by
  funext μ
  simp only [polynomialAverage, populationMean, Polynomial.eval_sub]
  exact integral_sub
    ((p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((q.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (.of_compactSpace _))

/-- Take the largest degree with a nonzero coefficient and no
information. A pair agreeing below it and at all pooled orders
leaves only that term in the difference. -/
theorem polynomial_from_pooled :
    FromMoments (Pooled S) (polynomialAverage p) ↔
      ∀ k, 0 < k → p.coeff k ≠ 0 → Pooled S k := by
  classical
  have eq (μ) : polynomialAverage p μ =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * moment j μ := polynomial_mean p μ
  constructor
  · intro h k hk hc
    by_contra hp
    let s := p.support.filter fun j => 0 < j ∧ ¬ Pooled S j
    have hs : s.Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hc, hk, hp⟩⟩
    let r := s.max' hs
    obtain ⟨hr, hr', hr''⟩ := Finset.mem_filter.mp (s.max'_mem hs)
    obtain ⟨μ, ν, hl, hd, hm⟩ := pooled_moment_witness hr' hr''
    have hh := sub_eq_zero.mpr (h μ ν hm)
    rw [eq, eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single r] at hh
    · rw [← mul_sub] at hh
      exact (mul_ne_zero (Polynomial.mem_support_iff.mp hr) (sub_ne_zero.mpr hd)) hh
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hv | hv
      · rw [hl i hv, sub_self]
      by_cases hn : p.coeff i = 0
      · simp [hn]
      have hi' := hr'.trans hv
      have hpi : Pooled S i := by
        by_contra he
        exact hv.not_ge (Finset.le_max' s i (Finset.mem_filter.mpr
          ⟨Polynomial.mem_support_iff.mpr hn, hi', he⟩))
      rw [hm i hi' hpi, sub_self]
    intro h'
    exact False.elim (h' (Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hr)))))
  intro h μ ν he
  rw [eq, eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : p.coeff j = 0
  · simp [hz]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [moment_zero, moment_zero]
  rw [he j hj (h j hj hz)]

theorem pooled_polynomial_iff (hs : Vanishing S) :
    Estimable S.pooled (polynomialAverage p) ↔ ∀ k, 0 < k → p.coeff k ≠ 0 → Pooled S k :=
  (pooled_estimable_iff hs (polynomialAverage_continuous p)).trans polynomial_from_pooled

def polynomialUtility (v : B → Polynomial ℝ) (μ : Population) (a : B) :=
  polynomialAverage (v a) μ

def RelevantDegree (v : B → Polynomial ℝ) (k : ℕ) :=
  0 < k ∧ ∃ a, Essential (polynomialUtility v) a ∧ ∃ b,
    Essential (polynomialUtility v) b ∧ (v a).coeff k ≠ (v b).coeff k

theorem pooled_polynomial_regret (hs : Vanishing S) (v : B → Polynomial ℝ) :
    (∃ R, ActsUniformly S.pooled (actionRegret (polynomialUtility v)) R) ↔
      ∀ k, RelevantDegree v k → Pooled S k := by
  rw [pooled_regret_iff (u := polynomialUtility v) hs (fun _ => polynomialAverage_continuous _)
    (fun _ => polynomialAverage_affine _)]
  have he (a b) : (fun μ => polynomialUtility v μ a - polynomialUtility v μ b) =
      polynomialAverage (v a - v b) := (polynomialAverage_sub _ _).symm
  simp_rw [he, pooled_polynomial_iff hs, Polynomial.coeff_sub, sub_ne_zero]
  constructor
  · rintro h k ⟨hk, a, ha, b, hb, he⟩
    exact h a ha b hb k hk he
  exact fun h a ha b hb k hk he => h k ⟨hk, a, ha, b, hb, he⟩

end Rati.SLT.DiscountProbe.FreshPanel
