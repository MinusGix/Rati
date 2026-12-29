/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuadraticScore
import RatiSLT.RelativeCubic

/-! # The null score of a mixture experiment

At the pure endpoint the score is the likelihood ratio
minus one. Its variance is Pearson chi-squared divergence
from the other endpoint to the pure endpoint.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {p q : ProbDist A ℝ} {s v : unitInterval}

def mixtureLaw (p q : ProbDist A ℝ) (s : unitInterval) :=
  ProbDist.mix s.val s.property.1 s.property.2 p q

def mixtureScore (p q : ProbDist A ℝ) (a : A) := q a / p a - 1

theorem mixtureLaw_zero (p q : ProbDist A ℝ) : mixtureLaw p q 0 = p := by
  ext a
  simp [mixtureLaw]

theorem mixtureLaw_positive (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (s : unitInterval) (a : A) : 0 < mixtureLaw p q s a :=
  cell_pos (hp a) (hq a) s.property

theorem mixtureScore_mean (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) :
    p.expect (mixtureScore p q) = 0 := by
  have h (a) : p a * mixtureScore p q a = q a - p a := by
    rw [mixtureScore, mul_sub, mul_div_cancel₀ _ (hp a).ne', mul_one]
  simp only [ProbDist.expect, h, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self]

theorem mixtureScore_second (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) :
    p.expect (fun x => mixtureScore p q x ^ 2) = p.referenceDistance p q := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hp a
  unfold mixtureScore
  field_simp
  ring

theorem mixtureLaw_ratio (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (s : unitInterval) (a : A) :
    mixtureLaw p q s a / p a = 1 + s.val * mixtureScore p q a := by
  rw [mixtureLaw, ProbDist.mix_apply, mixtureScore]
  have := hp a
  field_simp
  ring

theorem mixtureLaw_expect (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (s : unitInterval)
    (f : A → ℝ) : (mixtureLaw p q s).expect f =
      p.expect (fun a => (1 + s.val * mixtureScore p q a) * f a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← mixtureLaw_ratio hp, ← mul_assoc, mul_div_cancel₀ _ (hp a).ne']

theorem mixtureLog_eq (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (s : unitInterval) (a : A) :
    logEvidence (mixtureLaw p q) s a = log (1 + s.val * mixtureScore p q a) := by
  rw [logEvidence, logRatio, mixtureLaw_zero, mixtureLaw_ratio hp]

end Rati.SLT.Switch
