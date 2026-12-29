/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Prefix error rates of binary reports

Errors may depend arbitrarily on the entire underlying sequence.
An upper rate is an asymptotic bound on the fraction of changed
bits. Two reports can always be made indistinguishable at rate
one half by alternating their bits.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.BinaryReports
open Finset Filter
open scoped Topology

variable {X Y Z : ℕ → Bool} {a b : ℕ} {p q ε : ℝ}

def error (x y : Bool) : ℝ := if x = y then 0 else 1

def errors (X Y : ℕ → Bool) (n : ℕ) := ∑ i ∈ range n, error (X i) (Y i)

def Fits (Z X : ℕ → Bool) (p : ℝ) : Prop :=
  ∀ ε > p, ∀ᶠ n in atTop, errors Z X n ≤ ε * n

theorem error_nonneg (x y : Bool) : 0 ≤ error x y := by unfold error; split <;> norm_num

theorem error_le (x y : Bool) : error x y ≤ 1 := by unfold error; split <;> norm_num

theorem errors_succ (X Y : ℕ → Bool) (n : ℕ) :
    errors X Y (n + 1) = errors X Y n + error (X n) (Y n) := sum_range_succ _ _

theorem errors_add (X Y Z : ℕ → Bool) (n : ℕ) :
    errors X Y n ≤ errors Z X n + errors Z Y n := by
  rw [errors, errors, errors, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    cases X i <;> cases Y i <;> cases Z i <;> norm_num [error]

theorem errors_block (hab : a ≤ b) (he : ∀ j ∈ Set.Ico a b, X j ≠ Y j) :
    (b : ℝ) ≤ a + errors X Y b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hh : 0 ≤ errors X Y a := sum_nonneg fun _ _ => error_nonneg _ _
    exact le_add_of_nonneg_right hh
  | succ n hn ih =>
    have hx := ih (fun i hi => he i ⟨hi.1, hi.2.trans (Nat.lt_succ_self _)⟩)
    rw [errors_succ, error, ite_eq_right (he n ⟨hn, Nat.lt_succ_self _⟩), Nat.cast_succ]
    linarith only [hx]

theorem Fits.same (X : ℕ → Bool) : Fits X X 0 := by
  intro ε hε
  exact Eventually.of_forall fun n => by
    simpa [errors, error] using mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)

theorem Fits.combined (hx : Fits Z X p) (hy : Fits Z Y q) (hp : p + q < ε) :
    ∀ᶠ n in atTop, errors X Y n ≤ ε * n := by
  have he : 0 < (ε - (p + q)) / 2 := half_pos (sub_pos.mpr hp)
  filter_upwards [hx _ (lt_add_of_pos_right p he), hy _ (lt_add_of_pos_right q he)]
    with n hn hm
  apply (errors_add X Y Z n).trans
  apply (add_le_add hn hm).trans
  exact le_of_eq (by ring)

def alternate (X Y : ℕ → Bool) (n : ℕ) := if n % 2 = 0 then X n else Y n

theorem half_bound (h : ∀ n, Z n = X n ∨ Z (n + 1) = X (n + 1)) (n : ℕ) :
    errors Z X n ≤ (n : ℝ) / 2 + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [errors]
  | one =>
    have he := error_le (Z 0) (X 0)
    simpa only [errors, sum_range_one, Nat.cast_one] using
      he.trans (show (1 : ℝ) ≤ 1 / 2 + 1 by norm_num)
  | more n ih _ =>
    have ht : error (Z n) (X n) + error (Z (n + 1)) (X (n + 1)) ≤ 1 := by
      rcases h n with he | he
      · rw [he, show error (X n) (X n) = 0 by simp [error], zero_add]
        exact error_le _ _
      rw [he, show error (X (n + 1)) (X (n + 1)) = 0 by simp [error], add_zero]
      exact error_le _ _
    rw [errors_succ, errors_succ, Nat.cast_add, Nat.cast_ofNat]
    linarith only [ht, ih]

theorem fits_half (h : ∀ n, Z n = X n ∨ Z (n + 1) = X (n + 1)) : Fits Z X (1 / 2) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε - 1 / 2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht := (div_lt_iff₀' (sub_pos.mpr hε)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  linarith only [ht, half_bound h n]

theorem half_possible (X Y : ℕ → Bool) :
    Fits (alternate X Y) X (1 / 2) ∧ Fits (alternate X Y) Y (1 / 2) := by
  constructor <;> apply fits_half <;> intro n
  · by_cases he : n % 2 = 0
    · exact Or.inl (by simp [alternate, he])
    exact Or.inr (by simp [alternate, show (n + 1) % 2 = 0 by omega])
  by_cases he : n % 2 = 0
  · exact Or.inr (by simp [alternate, show (n + 1) % 2 ≠ 0 by omega])
  exact Or.inl (by simp [alternate, he])

theorem Fits.mono (hf : Fits Z X p) (hp : p ≤ q) : Fits Z X q :=
  fun _ h => hf _ (hp.trans_lt h)

end Rati.Learning.BinaryReports
