/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountShift

/-!
# Cost of smoothing the true count

Uniformly shifting a count by a small fraction of its standard
deviation has uniformly small cost, even for discontinuous
decisions. The smoothed test is suitable for replacing summands.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

open Rati.Math.MovingAverage

variable {n : ℕ} {h v : ℝ} (Q : ProbDist Bool ℝ) {z : Word n → ℝ}

theorem shift_nat (G : ℝ → ℝ) (hg : ∀ t, |G t| ≤ 1)
    (hv : 0 < v) (ha : v ≤ coinVar (Q true)) (hn : 0 < n) (k : ℕ) :
    (Q.iid n).expect (fun w => G (count w)) ≤
      (Q.iid n).expect (fun w => G (count w + k)) + k / √(n * v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := shift_le Q (fun t => G (t+k)) (fun _ => hg _) hv ha hn
    simp_rw [add_right_comm (count _) 1] at he
    rw [Nat.cast_succ, add_div]
    simp only [← add_assoc]
    linarith only [he, ih]

def lookup (z : Word n → ℝ) (x : ℝ) := (blend (shuffle n) x).expect z

theorem lookup_cont (z : Word n → ℝ) : Continuous (lookup z) := blend_test _ _

theorem lookup_bound (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) (t : ℝ) : |lookup z t| ≤ 1 := by
  obtain ⟨hl,hu⟩ := test_mem (blend (shuffle n) t) hz
  exact (abs_of_nonneg hl).le.trans hu

theorem lookup_shift (z : Word n → ℝ) (w : Word n) {t : ℝ} (ht : 0 ≤ t) :
    lookup z (count w + t) =
      (1 - Int.fract t) * lookup z (count w + ⌊t⌋₊) +
      Int.fract t * lookup z (count w + (↑(⌊t⌋₊ + 1 : ℕ) : ℝ)) := by
  rw [count_eq, ← Int.cast_natCast, ← Int.cast_natCast ⌊t⌋₊,
    ← Int.cast_natCast (⌊t⌋₊ + 1), ← Int.cast_add, ← Int.cast_add,
    Int.natCast_floor_eq_floor ht]
  unfold lookup
  rw [blend_int, blend_int, blend, expect_mix, Int.fract_intCast_add, Int.floor_intCast_add]
  simp [Int.natCast_floor_eq_floor ht, add_assoc]

theorem shift_real (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (ha : v ≤ coinVar (Q true)) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Q.iid n).expect z ≤ (Q.iid n).expect (fun w => lookup z (count w + t)) +
      t / √(n * v) := by
  simp_rw [lookup_shift z _ ht, expect_add, expect_const_mul]
  have kh : (⌊t⌋₊:ℝ) + Int.fract t = t := by
    rw [← Int.cast_natCast, Int.natCast_floor_eq_floor ht, Int.floor_add_fract]
  have hu := shift_nat Q (lookup z) (lookup_bound hz) hv ha hn
  have h₀ := mul_le_mul_of_nonneg_left (hu ⌊t⌋₊) (sub_nonneg.mpr (Int.fract_lt_one t).le)
  have h₁ := mul_le_mul_of_nonneg_left (hu (⌊t⌋₊ + 1)) (Int.fract_nonneg t)
  rw [Nat.cast_succ] at h₁
  rw [shuffle_test Q z]
  change (Q.iid n).expect (fun w => lookup z (count w)) ≤ _
  rw [show t / √(n * v) = ((⌊t⌋₊:ℝ) + Int.fract t) / √(n * v) by rw [kh],
    Nat.cast_succ]
  simp only [div_eq_mul_inv] at h₀ h₁ ⊢
  linarith only [h₀,h₁]

theorem smooth_true (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (ha : v ≤ coinVar (Q true)) (hn : 0 < n) (hh : 0 < h) :
    (Q.iid n).expect z ≤ (Q.iid n).expect (fun w => smooth h (lookup z) (count w)) +
      3 * h / √(n * v) := by
  let F (w : Word n) (t : ℝ) := lookup z (t + count w)
  have hc (w : Word n) : Continuous (F w) :=
    (lookup_cont z).comp (continuous_id.add continuous_const)
  have h₁ : Continuous (fun t => (Q.iid n).expect (fun w => F w t)) :=
    continuous_finsetSum _ fun w _ => continuous_const.mul (hc w)
  have h₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (0 + 3 * h)) :
      (Q.iid n).expect z - 3*h / √(n*v) ≤ (Q.iid n).expect (fun w => F w t) := by
    unfold F
    simp_rw [add_comm t (count _)]
    exact sub_le_iff_le_add.mpr ((shift_real Q hz hv ha hn ht.1).trans
      (add_le_add_right (div_le_div_of_nonneg_right
        (by simpa only [zero_add] using ht.2) (sqrt_nonneg _)) _))
  have he := smooth_lower hh h₁ h₂
  rw [sub_le_iff_le_add] at he
  simp only [expect] at he ⊢
  rw [smooth_sum F (Q.iid n).prob hc] at he
  have eq (w : Word n) : smooth h (F w) 0 = smooth h (lookup z) (count w) := by
    simpa only [zero_add] using (smooth_translate h (lookup z) 0 (count w)).symm
  simpa only [eq] using he

end Rati.Learning.CountSimulation
