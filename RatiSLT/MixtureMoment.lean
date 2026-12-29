/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureEntropy

/-! # Likelihood bounds for a single record

The exponential moment is centered at the mean log ratio
under r. The data may come from z anywhere further along
the segment.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Rati.Math

variable {A : Type*} [Fintype A] {p q r z : ProbDist A ℝ} {t u s : ℝ}

theorem mixture_log_second (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (hr : ∀ a, r a = cell (p a) (q a) t) :
    r.expect (fun a => logRatio p r a ^ 2) ≤ 4 * t ^ 2 * p.referenceDistance p q := by
  rw [ProbDist.expect, ProbDist.referenceDistance, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [logRatio, hr]
  exact cell_log_second (hp _) (hq _) ht

theorem mixture_log_moment (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hu : t ≤ u)
    (hr : ∀ a, r a = cell (p a) (q a) t) (hz : ∀ a, z a = cell (p a) (q a) u) :
    z.expect (fun a => exp (-(s / t * logRatio p r a))) ≤
      exp (-(s / t * klDiv r p) + 4 * s ^ 2 * p.referenceDistance p q -
        (u - t) * s * p.triangular q) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [ProbDist.expect, show ∀ x y z : ℝ, -x + y - z + 1 = 1 - x + y - z by intros; ring,
    ← z.sum_eq_one, klDiv, ProbDist.referenceDistance, ProbDist.triangular,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [logRatio, hr, hz]
  exact cell_log_moment (hp _) (hq _) ht hs hu

end Rati.SLT.Switch
