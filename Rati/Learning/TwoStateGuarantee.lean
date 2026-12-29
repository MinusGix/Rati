/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateRecord

/-!
# A uniform bound on all decision losses

The available biases may depend on the reporting device. A bound
on rounding each coin is enough to choose one encoder that works
simultaneously for all priors and all bounded decision problems.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y M : Type*} [Fintype Y] [Fintype M]
    (K : Channel Bool Y ℝ) (G : Channel Y M ℝ)

theorem gap_left (t : ℝ) : gap (G.comp K) K t ≤ position K t ^ 2 / 2 := by
  have h := tangent K 0 t
  simp only [fraction_zero, mul_zero, Finset.sum_const_zero, sub_zero] at h
  have e := share_le K G t ∅
  simp only [share, Finset.sum_empty, mul_zero, Finset.sum_const_zero] at e
  exact (sub_le_self _ e).trans h

theorem gap_right (t : ℝ) : gap (G.comp K) K t ≤ (2 - position K t) ^ 2 / 2 := by
  have h := tangent K 2 t
  simp only [fraction_two, mul_one] at h
  have e := share_le K G t Finset.univ
  simp only [share, ProbDist.sum_eq_one, mul_one] at e
  rw [gap, sub_sq_comm]
  exact (sub_le_sub_left e _).trans h

namespace Budget

variable (b : Budget) {k : ℕ} (q : Y → ℝ) (hq : ∀ y, q y ∈ Icc (0 : ℝ) 1)

theorem gap_inside {i : ℕ} {t : ℝ} (hi : i < k)
    (h : |position K t - b.mark k i| ≤ b.scale k)
    (a : ∀ y, q y ≤ 2 * b.r * b.target K k y)
    (c : ∀ y, 1 - q y ≤ 2 * b.r * (1 - b.target K k y)) :
    gap ((b.encode K q k hq).comp K) K t ≤ b.value k := by
  have g := share_le K (b.encode K q k hq) t (initial k i)
  have d := Finset.sum_le_sum (s := Finset.univ) (fun y _ => b.regret_le K q hq hi h a c y)
  rw [← Finset.mul_sum] at d
  simp only [regret, Finset.sum_sub_distrib] at d
  have e : ∑ y, left K t y = curve K t := rfl
  rw [e] at d
  have w : (position K t - b.mark k i) ^ 2 ≤ b.scale k ^ 2 :=
    sq_le_sq.mpr (h.trans (le_abs_self _))
  have p : 0 ≤ 2 * b.r := by have := b.pos; positivity
  have f := mul_le_mul_of_nonneg_left ((tangent K (b.mark k i) t).trans
    (div_le_div_of_nonneg_right w (by norm_num))) p
  rw [gap, value]
  linarith only [d, g, f]

/-- Upper bound using a specified rounding of the ideal coin at each outcome. -/
theorem encode_le [Nonempty Y] (a : ∀ y, q y ≤ 2 * b.r * b.target K k y)
    (c : ∀ y, 1 - q y ≤ 2 * b.r * (1 - b.target K k y)) :
    ((b.encode K q k hq).comp K).deficiency K ≤ b.value k := by
  apply deficiency_le _ _ (b.value_pos k).le
  intro t ht
  have e := position_mem K ht
  rcases b.cover k (position K t) with h | h | ⟨i, hi, h⟩
  · refine (gap_left K _ t).trans ?_
    rw [← endpoint]
    gcongr
    exact e.1
  · refine (gap_right K _ t).trans ?_
    rw [← endpoint]
    gcongr
    exact sub_nonneg.mpr e.2
  exact b.gap_inside K q hq hi h a c

/-- Only one coin is required, and its two results select adjacent labels. -/
theorem achieve [Nonempty Y] (k : ℕ) {A : Set ℝ} (h : b.Rounds A) :
    ∃ G : Channel Y (Fin (k + 1)) ℝ, Uses A G ∧ (G.comp K).deficiency K ≤ b.value k := by
  choose q hA hq a c using fun y => h (b.target K k y) (fraction_mem K _ _)
  exact ⟨_, b.encode_uses K q hq k hA, b.encode_le K q hq a c⟩

end Budget

end Rati.Learning.Channel.TwoState.Storage
