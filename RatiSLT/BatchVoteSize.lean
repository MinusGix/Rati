/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchLinearVote

/-!
# Select a majority block of controlled size

Discarding excess actions lets the vote operate in its linear
regime. At any fixed tolerance the retained information is a
positive fraction of the information capped at one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

variable {m k s : ℕ} {d u : ℝ}

def scale (s : ℕ) (d : ℝ) := d * slope s

theorem scale_sq (s : ℕ) (d : ℝ) :
    scale s d ^ 2 ≤ info s d ∧ info s d ≤ 3 * scale s d ^ 2 := by
  rw [scale, mul_pow, info, mul_comm (d ^ 2)]
  exact ⟨mul_le_mul_of_nonneg_right (slope_upper s) (sq_nonneg _),
    by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (slope_lower s) (sq_nonneg _)⟩

theorem scale_pos (hs : 0 < s) (hd : 0 < d) : 0 < scale s d := by
  have a := (info_pos hs hd).trans_le (scale_sq s d).2
  exact lt_of_le_of_ne (mul_nonneg hd.le (slope_nonneg s)) fun e =>
    by rw [← show (0 : ℝ) = scale s d from e] at a; norm_num at a

theorem scale_le (h : info s d ≤ u ^ 2) (hu : 0 ≤ u) : scale s d ≤ u :=
  (le_abs_self _).trans ((sq_le_sq.mp ((scale_sq _ _).1.trans h)).trans_eq (abs_of_nonneg hu))

theorem select_block (hk : 0 < k) (hm : k ≤ m) (hd : 0 < d) (hu : u ∈ Ioc (0 : ℝ) 1)
    (h : d ≤ u) :
    ∃ s, 0 < s ∧ s * k ≤ m ∧ info s d ≤ u ^ 2 ∧
      (u ^ 2 / (6 * k)) * min 1 (info m d) ≤ scale s d ^ 2 := by
  have h2 := pow_le_pow_left₀ hd.le h 2
  have ha := sq_pos_of_pos hd
  let n := ⌊u ^ 2 / d ^ 2⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div ha).mpr h2)
  have h₁ : info n d ≤ u ^ 2 := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have h₂ : u ^ 2 ≤ 2 * info n d := by
    have hlt := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (u ^ 2 / d ^ 2))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold info
    change u ^ 2 < ((n : ℝ) + 1) * d ^ 2 at hlt
    nlinarith only [hlt, mul_le_mul_of_nonneg_right hn' ha.le]
  let s := min (m / k) n
  refine ⟨s, lt_min (Nat.div_pos hm hk) hn,
    (Nat.mul_le_mul_right k (min_le_left _ _)).trans (Nat.div_mul_le_self _ _),
    le_trans (b := info n d) ?_ h₁, ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) ha.le
  have h₃ : u ^ 2 * min 1 (info m d) ≤ 2 * k * info s d := by
    have kp : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rcases le_total (m / k) n with hmn | hmn
    · rw [show s = m / k from min_eq_left hmn]
      have h₄ : u ^ 2 ≤ 1 := pow_le_one₀ hu.1.le hu.2
      have v : 0 ≤ info m d := by unfold info; positivity
      refine (mul_le_of_le_one_left (le_min zero_le_one v) h₄).trans
        ((min_le_right _ _).trans ?_)
      rw [info, info, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (block_size hk hm) ha.le
    rw [show s = n from min_eq_right hmn]
    have v : 0 ≤ info n d := by unfold info; positivity
    exact (mul_le_of_le_one_right (sq_nonneg u) (min_le_left _ _)).trans
      (h₂.trans (mul_le_mul_of_nonneg_right (by linarith) v))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [h₃, mul_le_mul_of_nonneg_left (scale_sq s d).2 (Nat.cast_nonneg (α := ℝ) k)]

theorem vote_approx (hs : 0 < s) (hd : 0 < d) (hu : u ∈ Ioc (0 : ℝ) 1)
    (h : d ≤ u) (a : info s d ≤ u ^ 2) (x : Signal) :
    |((records s d).law x).expect (fun w => sign (vote hs w)) / scale s d - x.val| ≤
      4 * u := by
  apply (abs_sub_le _ (response d x) x.val).trans
  have b := vote_linear hs x (a.trans (pow_le_one₀ hu.1.le hu.2))
  have pos := scale_pos hs hd
  have c : response d x * scale s d = tanh (d * x.val) * slope s := by
    rw [response, scale, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
  rw [div_sub' pos.ne', mul_comm (scale s d) (response d x), c, abs_div, abs_of_pos pos]
  have e : info s d / scale s d ≤ 3 * scale s d :=
    (div_le_iff₀ pos).mpr (by linarith only [(scale_sq s d).2])
  have f := (div_le_div_of_nonneg_right b pos.le).trans e
  linarith only [f, response_bias hd x, scale_le a hu.1.le,
    pow_le_pow_left₀ hd.le h 2, mul_le_of_le_one_right hu.1.le hu.2]

end Rati.SLT.DiscountProbe.FreshPanel
