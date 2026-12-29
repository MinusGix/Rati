/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAuditFit

/-!
# The value of the five-action test bounds every extra decision gain

One simulator works under every prior. Each row pays at most the
sum of the column allowances times the common factor.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

variable (n : Noise) {Y : Type} [Fintype Y] (K : Channel State Y ℝ)

theorem simulate : (bitChannel n).Simulates K
    (factor n * ∑ y, radius n (column K y)) := by
  obtain ⟨G, b, off, pair, top⟩ := fit n K
  let H := G.comp (bitChannel n)
  let R := fun y => radius n (column K y)
  let M := fun y => center (column K y)
  have m : ∑ y, M y = 1 := center_sum K
  have c := balance n
  have d (y) := fits n (column K y)
  refine ⟨G, ?_⟩
  rintro ⟨i, j⟩
  change tvDist (K (i, j)) (H (i, j)) ≤ factor n * ∑ y, R y
  by_cases e : i = j
  · subst j
    by_cases h : i = b
    · subst i
      rw [tvDist_symm, tvDist_eq_sum_max, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => top_error c (d y) b (top y)
    obtain rfl : i = !b := by cases i <;> cases b <;> simp_all
    rw [tvDist_eq_sum_max]
    refine le_trans (b := ∑ y, (factor n * R y +
      (2 - ratio n) * (M y - target n K y))) ?_ ?_
    · refine Finset.sum_le_sum fun y _ => ?_
      have a : H (!b, !b) y = 2 * target n K y - H (b, b) y :=
        eq_sub_of_add_eq' (pair y)
      rw [a]
      exact bottom_error c (d y) b (top y)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      m, ProbDist.sum_eq_one, sub_self, mul_zero, add_zero]
  obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
  rw [tvDist_eq_sum_max]
  refine le_trans (b := ∑ y, (factor n * R y +
    tilt n * (M y - K (!i, i) y))) ?_ ?_
  · refine Finset.sum_le_sum fun y _ => ?_
    rw [show H (i, !i) y = target n K y from off i y]
    exact off_error c (d y) i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    m, ProbDist.sum_eq_one, sub_self, mul_zero, add_zero]

theorem power [Nonempty Y] :
    (bitChannel n).deficiency K ≤
      scale n * (K.bayesValue (prior n) (test n) - base n) := by
  have e := simulates_iff_deficiency.mp (simulate n K)
  rw [total] at e
  rw [scale, div_mul_eq_mul_div, mul_div_assoc]
  exact e

end Rati.Condensation.NoisyParity.Words.Public.Audit
