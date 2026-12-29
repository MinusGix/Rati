/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordPosterior
import Rati.Learning.BayesLoss

/-! # Expectations of the limiting posterior

Test the posterior against a continuous function bounded on the
probability simplex. The average can be taken under each true
state separately or under the prior predictive distribution.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}
open Channel
variable {g : (Θ → ℝ) → ℝ} {B : ℝ}

theorem measurable_limitPosterior (F : Θ → ProbePlan) (x : Θ → ℝ) (hi : 0 < π i) :
    Measurable (fun s => (limitPosterior π F x i hi s).prob) := by
  have hm (j) : Measurable (fun s => limitWeight π F x i s j) :=
    measurable_const.mul ((measurable_densityLimit _ _ _ _).ennreal_toReal)
  exact Measurable.of_eval fun j => (hm j).div
    (Finset.measurable_fun_sum Finset.univ fun k _ => hm k)

theorem limitPosterior_integrable (F : Θ → ProbePlan) (x : Θ → ℝ) (hi : 0 < π i)
    (hg : Continuous g) (hb : ∀ p : ProbDist Θ ℝ, ‖g p.prob‖ ≤ B) :
    Integrable (fun s => g (limitPosterior π F x i hi s).prob) ((F i).actionLaw (x i)) :=
  (integrable_const B).mono'
    (hg.measurable.comp (measurable_limitPosterior _ _ _)).aestronglyMeasurable
    (Eventually.of_forall fun _ => hb _)

theorem law_expect_integral (H : ProbePlan) (u : ℝ) (g : Row n → ℝ) :
    (H.law u n).expect g = ∫ s, g (history coord n s) ∂H.actionLaw u := by
  have hx := H.follows_actionLaw u n
  rw [← integral_map hx.measurable.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    hx.map_eq, ProbDist.integral_toPMF]

theorem posterior_expect_limit (F : Θ → ProbePlan) (x : Θ → ℝ) (hi : 0 < π i)
    (hg : Continuous g) (hb : ∀ p : ProbDist Θ ℝ, ‖g p.prob‖ ≤ B) :
    Tendsto (fun n => ((F i).law (x i) n).expect fun a =>
      g ((recordChannel F x n).reversal π a).prob) atTop
        (𝓝 (∫ s, g (limitPosterior π F x i hi s).prob ∂(F i).actionLaw (x i))) := by
  simp only [law_expect_integral]
  refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_
    (integrable_const _) (fun n => Eventually.of_forall fun s => hb _) ?_
  · intro n
    exact ((measurable_of_finite (fun a => g ((recordChannel F x n).reversal π a).prob)).comp
      (continuous_history n).measurable).aestronglyMeasurable
  filter_upwards [ae_recordPosterior F x hi] with s hs
  exact hg.continuousAt.tendsto.comp hs.1

/-- Expectation under the limiting prior predictive law. A state
of zero prior mass contributes zero even if its own posterior
limit has not been specified. -/
def limitingMean (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ) (g : (Θ → ℝ) → ℝ) :=
  ∑ i, if hi : 0 < π i then
    π i * ∫ s, g (limitPosterior π F x i hi s).prob ∂(F i).actionLaw (x i)
    else 0

theorem predictive_mean_limit (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (hg : Continuous g) (hb : ∀ p : ProbDist Θ ℝ, ‖g p.prob‖ ≤ B) :
    Tendsto (fun n => ((recordChannel F x n).marginal π).expect fun a =>
      g ((recordChannel F x n).reversal π a).prob) atTop (𝓝 (limitingMean π F x g)) := by
  simp only [marginal_expect_rows, limitingMean]
  refine tendsto_finsetSum _ fun i _ => ?_
  split
  · next hi => exact (posterior_expect_limit F x hi hg hb).const_mul _
  next hi =>
    rw [not_lt] at hi
    simpa only [hi.antisymm (π.nonneg i), zero_mul] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

theorem limitingMean_zero_iff (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (hg : Continuous g) (hn : ∀ p : ProbDist Θ ℝ, 0 ≤ g p.prob)
    (hb : ∀ p : ProbDist Θ ℝ, ‖g p.prob‖ ≤ B) :
    limitingMean π F x g = 0 ↔
      ∀ i (hi : 0 < π i), ∀ᵐ s ∂(F i).actionLaw (x i),
        g (limitPosterior π F x i hi s).prob = 0 := by
  have h (i : Θ) (hi : 0 < π i) :
      0 ≤ ∫ s, g (limitPosterior π F x i hi s).prob ∂(F i).actionLaw (x i) :=
    integral_nonneg fun _ => hn _
  have he (i : Θ) (hi : 0 < π i) :=
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun s => hn (limitPosterior π F x i hi s)))
      (limitPosterior_integrable F x hi hg hb)
  rw [limitingMean, Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h₀ i hi
      have hh := h₀ i (Finset.mem_univ i)
      rw [dite_eq_left hi] at hh
      exact (he i hi).mp ((mul_eq_zero.mp hh).resolve_left hi.ne')
    intro h₀ i _
    split
    · next hi => rw [(he i hi).mpr (h₀ i hi), mul_zero]
    rfl
  intro i _
  split
  · next hi => exact mul_nonneg hi.le (h i hi)
  exact le_rfl

end Rati.SLT.DiscountProbe.ProbePlan
