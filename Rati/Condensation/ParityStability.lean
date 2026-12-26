/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAlignment

/-!
# Quantitative identification with average errors in a likelihood table

A near fit can get some cells entirely wrong. The average absolute error
still controls the noise and both recovered bits up to a common flip.
The statement is deterministic and uses the true product weights.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

namespace Fit

variable {E : Type} [Fintype E] (μ : Law E) (b a : E → Bool × Bool)

/-- A candidate need not already give a normalized table. -/
def model (n : Noise) (b : E → Bool × Bool) : Ratios E :=
  fun w v => 4 * cell n (b w).1 (b v).2

private theorem cell_error (n m : Noise) (x y z t : Bool) :
    |4 * cell n x y - 4 * cell m z t| = 2 * |n.p - m.p| +
      2 * (1 - 2 * max n.p m.p) * miss (decide (x = y)) (decide (z = t)) := by
  rcases le_total n.p m.p with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    by_cases f : x = y <;> by_cases g : z = t <;>
      simp only [cell,miss,f,g,↓reduceIte,decide_true,decide_false,Bool.false_eq_true,
        Bool.true_eq_false] <;>
      first | rw [abs_of_nonpos (by linarith [n.small,m.small])]; ring
            | rw [abs_of_nonneg (by linarith [n.small,m.small])]; ring
  rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases f : x = y <;> by_cases g : z = t <;>
    simp only [cell,miss,f,g,↓reduceIte,decide_true,decide_false,Bool.false_eq_true,
      Bool.true_eq_false] <;>
    first | rw [abs_of_nonpos (by linarith [n.small,m.small])]; ring
          | rw [abs_of_nonneg (by linarith [n.small,m.small])]; ring

/-- Exact decomposition into noise error and incorrect cell signs. -/
theorem distance_eq (n m : Noise) :
    distance μ (model n b) (model m a) = 2 * |n.p - m.p| +
      2 * (1 - 2 * max n.p m.p) * mismatch μ b a := by
  simp only [distance,model,cell_error,ProbDist.expect_add,ProbDist.expect_const,
    ProbDist.expect_const_mul,mismatch]

/-- The stability bound uses only the true noise, even if the
candidate noise is arbitrarily close to one half. -/
theorem stable (n m : Noise) :
    ∃ k, max (2 * |n.p - m.p|) ((1 - 2 * n.p) * errors μ b (orientBy k ∘ a)) ≤
      distance μ (model n b) (model m a) := by
  obtain ⟨k,h,l⟩ := align μ b a
  have pos : 0 ≤ 1 - 2 * max n.p m.p := by
    have w := max_lt n.small m.small
    linarith
  have d : 0 ≤ mismatch μ b a := by
    unfold mismatch
    rw [← μ.p.expect_const 0]
    apply μ.p.expect_mono
    intro w
    rw [← μ.p.expect_const 0]
    exact μ.p.expect_mono fun v => by unfold miss; split <;> norm_num
  refine ⟨k,?_⟩
  rw [distance_eq,max_le_iff]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have e := mul_le_mul_of_nonneg_left l pos
  rcases le_total n.p m.p with p|p
  · rw [max_eq_right p] at e ⊢
    rw [abs_of_nonpos (sub_nonpos.mpr p)]
    linarith only [e,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p)]
  rw [max_eq_left p] at e ⊢
  linarith only [e,abs_nonneg (n.p - m.p)]

end Fit

open Fit
open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

/-- Any candidate fitting an estimated table at least as well as the
true model has small total bit error after choosing one orientation.
An extra optimization tolerance is allowed. -/
theorem Experiment.fit (e : Experiment n μ x b) (table : Ratios E)
    (m : Noise) (a : E → Bool × Bool) {η : ℝ}
    (ok : distance μ (Fit.model m a) table ≤ distance μ (Fit.model n b) table + η) :
    ∃ k, max (2 * |n.p - m.p|) ((1 - 2 * n.p) * errors μ b (orientBy k ∘ a)) ≤
      2 * distance μ (μ.likelihood (x false) (x true)) table + η := by
  have h : μ.likelihood (x false) (x true) = Fit.model n b := funext fun w => funext (e.ratio w)
  obtain ⟨k,r⟩ := stable μ b a n m
  refine ⟨k,(r.trans (triangle _ _ _ table)).trans ?_⟩
  rw [h,symmetric μ table]
  linarith only [ok]

end Rati.Condensation.NoisyParity.Refined
