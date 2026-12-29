/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderHorizon
import Rati.LogicalInduction.EffectiveTraderReserve

/-!
# Attaining the finite-horizon value forces an opening jump

At a discount just below the fair one, the continuation cannot finance
the target. The opening sale must reach it on the false branch. Just
above the fair discount the false branch cannot reach the target and
the trader must buy. This uses only solvency and the fair continuation
bound, with no regularity required after the first round.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

/-- Continuity in the current rational discount at one specified history and price. -/
def PointContinuous (f : Rule) (s : List ℚ) (d : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ x : ℚ, 0 ≤ x → x ≤ 1 →
    |x - d| ≤ δ → |f s x - f s d| ≤ ε

variable {T : ℕ} {f : Rule} {b H x : ℚ}

private theorem opening (cash : 0 < b) (pos : 0 < T)
    (solv : Solvent b f) (hit : Forces b f H T) (large : ((T : ℚ) + 1) * b ≤ H)
    (nn : 0 ≤ x) (unit : x ≤ 1) :
    ((T : ℚ) + 1) * b ≤ branch b f [] x ∨
      ((T : ℚ) + 1) * b ≤ T * capital b f [x] := by
  have one : (1 : ℚ) ≤ T := by exact_mod_cast pos
  have valid : Valid [x] := valid_cons (by simp [Valid]) nn unit
  have keep := (solv.2 [] (by simp [Valid]) x nn unit).1
  by_contra! low
  have below : Below b f H [x] := by
    rw [Below, Below]
    exact ⟨by linarith only [large, mul_le_mul_of_nonneg_right one cash.le, cash],
      (le_mul_of_one_le_left keep one).trans_lt (low.2.trans_le large), low.1.trans_le large⟩
  have budget : (↑(T - 1 : ℕ) + 1 : ℚ) * capital b f [x] < H := by
    rw [← Nat.cast_succ, show (T - 1).succ = T by omega]
    exact low.2.trans_le large
  obtain ⟨ok, length, miss⟩ := Horizon.fair_below solv (T - 1) valid below budget
  exact hit _ ok (length.trans (by simp only [List.length_cons, List.length_nil]; omega)) miss

private theorem sell (cash : 0 < b) (pos : 0 < T)
    (solv : Solvent b f) (hit : Forces b f H T) (large : ((T : ℚ) + 1) * b ≤ H)
    (nn : 0 ≤ x) (unit : x < 1) (low : x < 1 / ((T : ℚ) + 1)) : f [] x ≤ -b := by
  rcases opening cash pos solv hit large nn unit.le with sold | saved
  · have one : (1 : ℚ) ≤ T := by exact_mod_cast pos
    by_contra! small
    rw [branch, capital, capital] at sold
    linarith only [sold, mul_lt_mul_of_pos_right small (sub_pos.mpr unit),
      mul_le_mul_of_nonneg_right one cash.le, mul_nonneg cash.le nn]
  have safe := (solv.2 [] (by simp [Valid]) x nn unit.le).2
  have money := balance b f [] x
  rw [capital] at money
  have bound : (1 - x) * capital b f [x] ≤ b := by
    linarith only [money, mul_nonneg nn safe]
  have cheap := (lt_div_iff₀ (by positivity : 0 < (T : ℚ) + 1)).mp low
  linarith only [mul_lt_mul_of_pos_right cheap cash,
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℚ) T),
    mul_le_mul_of_nonneg_left saved (sub_pos.mpr unit).le]

private theorem buy (cash : 0 < b) (pos : 0 < T)
    (solv : Solvent b f) (hit : Forces b f H T) (large : ((T : ℚ) + 1) * b ≤ H)
    (nn : 0 ≤ x) (unit : x ≤ 1) (high : 1 / ((T : ℚ) + 1) < x) : 0 < f [] x := by
  rcases opening cash pos solv hit large nn unit with sold | saved
  · have safe := (solv.2 [] (by simp [Valid]) x nn unit).1
    have money := balance b f [] x
    rw [capital] at money
    have above := (div_lt_iff₀ (by positivity : 0 < (T : ℚ) + 1)).mp high
    linarith only [money, mul_lt_mul_of_pos_right above cash,
      mul_nonneg (sub_nonneg.mpr unit) safe, mul_le_mul_of_nonneg_left sold nn]
  by_contra! nonpos
  have loss := mul_nonpos_of_nonpos_of_nonneg nonpos nn
  rw [capital, capital] at saved
  linarith only [cash, saved, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) T) loss]

/-- With positive capital and at least one round, continuity at the
opening fair discount alone excludes the sharp unrestricted target. -/
theorem strict_scaled (cash : 0 < b) (pos : 0 < T)
    (solv : Solvent b f) (hit : Forces b f H T)
    (cont : PointContinuous f [] (1 / ((T : ℚ) + 1))) :
    H < ((T : ℚ) + 1) * b := by
  by_contra! large
  let d := 1 / ((T : ℚ) + 1)
  have dp : 0 < d := by unfold d; positivity
  have small : d < 1 :=
    (div_lt_iff₀ (by positivity : 0 < (T : ℚ) + 1)).mpr
      (by linarith only [show (0 : ℚ) < T by exact_mod_cast pos])
  obtain ⟨δ, posδ, close⟩ := cont (b / 2) (half_pos cash)
  let r := min δ (min d (1 - d))
  have rp : 0 < r := lt_min posδ (lt_min dp (sub_pos.mpr small))
  have near : r ≤ δ := min_le_left ..
  have dx : 0 ≤ d - r := sub_nonneg.mpr ((min_le_right ..).trans (min_le_left ..))
  have dy : d + r ≤ 1 := by
    have room : r ≤ 1 - d := (min_le_right ..).trans (min_le_right ..)
    linarith only [room]
  have down := sub_lt_self d rp
  have up := lt_add_of_pos_right d rp
  have left := sell cash pos solv hit large dx (down.trans small) down
  have right := buy cash pos solv hit large (dp.trans up).le dy up
  have xnear : |d - r - d| ≤ δ := by
    rwa [show d - r - d = -r by ring, abs_neg, abs_of_pos rp]
  have ynear : |d + r - d| ≤ δ := by rwa [add_sub_cancel_left, abs_of_pos rp]
  have lower := (abs_le.mp (close (d - r) dx (down.trans small).le xnear)).1
  have upper := (abs_le.mp (close (d + r) (dp.trans up).le dy ynear)).2
  linarith only [left, right, lower, upper]

theorem strict (pos : 0 < T) (solv : Solvent 1 f) (hit : Forces 1 f H T)
    (cont : PointContinuous f [] (1 / ((T : ℚ) + 1))) : H < (T : ℚ) + 1 := by
  simpa using strict_scaled zero_lt_one pos solv hit cont

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
