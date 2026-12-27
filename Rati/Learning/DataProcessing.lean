/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Information

/-!
# Data processing for finite observation laws

A fixed channel preserves support containment and contracts KL divergence.
-/

namespace Rati.Learning

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem AbsCont.bind {p q : ProbDist X ℝ} (h : AbsCont p q) (K : Channel X Y ℝ) :
    AbsCont (p.bind K.kernel) (q.bind K.kernel) := by
  intro y hp hq
  apply hp
  rw [ProbDist.bind_apply] at hq ⊢
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => mul_nonneg (q.nonneg x) ((K x).nonneg y))).mp hq
  refine Finset.sum_eq_zero fun x hx => ?_
  by_cases hpx : p x = 0
  · rw [hpx, zero_mul]
  · rw [(mul_eq_zero.mp (hz x hx)).resolve_left (h x hpx), mul_zero]

/-- Postprocessing the observation cannot increase KL divergence. -/
theorem Channel.klDiv_bind_le (K : Channel X Y ℝ) (p q : ProbDist X ℝ) (habs : AbsCont p q) :
    klDiv (p.bind K.kernel) (q.bind K.kernel) ≤ klDiv p q := by
  unfold klDiv
  calc ∑ y : Y, (p.bind K.kernel y) * Real.log (p.bind K.kernel y / q.bind K.kernel y)
      ≤ ∑ y : Y, ∑ θ : X, (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [ProbDist.bind_apply]
        refine log_sum_ineq Finset.univ
          (fun θ => p θ * K θ y) (fun θ => q θ * K θ y)
          (fun θ _ => mul_nonneg (p.nonneg θ) ((K θ).nonneg y))
          (fun θ _ => mul_nonneg (q.nonneg θ) ((K θ).nonneg y))
          (fun θ _ hne => mul_ne_zero (habs θ (left_ne_zero_of_mul hne))
            (right_ne_zero_of_mul hne))
    _ = ∑ θ : X, ∑ y : Y, (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) :=
        Finset.sum_comm
    _ = ∑ θ : X, p θ * Real.log (p θ / q θ) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        have hterm : ∀ y : Y,
            (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) =
              K θ y * (p θ * Real.log (p θ / q θ)) := by
          intro y
          by_cases hK : K θ y = 0
          · simp [hK]
          · rw [mul_div_mul_right _ _ hK]
            ring
        simp_rw [hterm, ← Finset.sum_mul, (K θ).sum_eq_one, one_mul]

end Rati.Learning
