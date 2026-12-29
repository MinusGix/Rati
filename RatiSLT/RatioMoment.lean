/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RelativeCubic
import Rati.Learning.EmpiricalFrequency

/-! # Moments under a product reference

Independence concerns a record conditional on a fixed signal.
It need not survive averaging over the unknown signal.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Rati.Math

variable {A : Type*} [Fintype A] {p q r z : ProbDist A ℝ} {t u s : ℝ}

theorem ratioMoment_iid (p q : ProbDist A ℝ) (m k : ℕ) :
    ratioMoment (p.iid m) (q.iid m) k = (ratioMoment p q k) ^ m := by
  simp only [ratioMoment, ProbDist.iid_apply, ← Finset.prod_div_distrib, ← Finset.prod_pow]
  rw [ProbDist.iid_factor _ _ (fun _ a => (q a / p a) ^ k), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem ratioMoment_two (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) :
    ratioMoment p q 2 = 1 + p.referenceDistance p q := by
  have he (a) : (p a - q a) ^ 2 / p a = p a - 2 * q a + p a * (q a / p a) ^ 2 := by
    have := hp a
    field_simp
    ring
  simp only [ratioMoment, ProbDist.expect, ProbDist.referenceDistance, he,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_eq_one, q.sum_eq_one]
  ring

end Rati.SLT.Switch
