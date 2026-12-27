/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OrthogonalBlocks

/-!
# Integral realization of finite contact as a signed statistic
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Finset
variable {m n k : ℕ} {σ : Law Bool} {F : ℝ[X]} {P : ℤ[X]} {q : ℝ}

private theorem order_le (z : F ≠ 0) (a : (X - C (σ.p true)) ^ k ∣ F) :
    k ≤ F.natDegree := by
  simpa [natDegree_pow] using natDegree_le_of_dvd a z

/-- Vanishing to order k kills every test of fewer than k coordinates,
even tests that distinguish the individual positions in a block. -/
theorem polar_below (b : F.natDegree ≤ m) (a : (X - C (σ.p true)) ^ k ∣ F) :
    OrthogonalBelow σ k (polar m F) := by
  induction m generalizing k F with
  | zero =>
    by_cases z : F = 0
    · subst F
      simpa [polar] using (OrthogonalBelow.zero (m := width 0) (μ := σ) (k := k))
    intro s h
    exact ((order_le z a).trans b).not_gt (Nat.zero_le _ |>.trans_lt h) |>.elim
  | succ m ih =>
    by_cases z : F = 0
    · rw [z, ← C_0, show polar (m + 1) (C (0 : ℝ)) = fun _ => 0 from funext (polar_C _ _)]
      exact OrthogonalBelow.zero
    have c := (order_le z a).trans b
    have h := ih (lower_degree b (σ.p true))
      (dvd_sub a (dvd_mul_of_dvd_right (pow_dvd_pow _ c) _))
    rw [show polar (m + 1) F = _ from funext (polar_step F (σ.p true) (m := m))]
    refine (h.pad (m + 1)).sub (OrthogonalBelow.scale (OrthogonalBelow.sum ?_) _)
    intro s e
    have l : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp e).1)
    have t : s.card ≤ m + 1 := by simpa using s.card_le_univ
    have d : ((X - C (σ.p true)) ^ (m + 1 - s.card)).natDegree ≤ m := by
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      omega
    have r := (ih d (dvd_refl _)).blocks (contrast_below σ s)
    simp only [mul_comm (contrast _ _ _)]
    exact r.mono (by omega)

/-- An integer-valued statistic with the prescribed mean after
conditioning on any r of the original bits. -/
theorem Contact.polar {r : ℕ} (a : Contact (σ.p true) q (r + 1) P) (b : P.natDegree ≤ m) :
    Centered (fun _ => σ) r (fun w => ((BitPoly.polar m P w : ℤ) : ℝ) - q) := by
  have l : (P.map (algebraMap ℤ ℝ) - C q).natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans b) (by simp))
  have t := below_succ.mp (polar_below (σ := σ) l a)
  convert t using 1
  funext w
  simp [polar_sub, polar_map]

end Rati.Condensation.Law.BitPoly
