/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySolution
import Rati.Condensation.ParityPeakCertificate

/-!
# Testing which side of the private-mask transition a source occupies

The test uses rational arithmetic. A declared improvement must beat
the upper endpoint of a certified threshold bracket. A declaration
of no improvement must clear its lower endpoint.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set Masks

open Priority

inductive Verdict
  | noGain
  | helps
  | undecided
  deriving Repr, DecidableEq

def Verdict.valid (n : Noise) : Verdict → Prop
  | .noGain => ¬ Helps n
  | .helps => Helps n
  | .undecided => True

def low : ℚ := 0.15895568287411615623
def high : ℚ := 0.15895568287411615823

theorem bracket : (low : ℝ) ≤ star.p ∧ star.p ≤ (high : ℝ) := by
  have h := Trial.peak_precise.2
  norm_num [low,high] at h ⊢
  exact h

/-- A rational enclosure can be refined between observations. -/
structure Window where
  lo : ℚ
  hi : ℚ
  valid : (lo : ℝ) ≤ star.p ∧ star.p ≤ (hi : ℝ)

def fixed : Window := ⟨low,high,bracket⟩

/-- A one-sided separation test with squared radius B/N. -/
def clear (N B : ℕ) (gap : ℚ) :=
  decide (B ≤ N ∧ 0 < gap ∧ (B : ℚ) ≤ N * gap^2)

/-- Inputs are the alphabet size per reader, the number of independent
observations, a requested failure exponent k and the fitted noise. -/
def Window.screen (W : Window) (d N k : ℕ) (p : ℚ) : Verdict :=
  if clear N (4 * (k+2)) (p-W.hi) then .helps
  else if clear N (9 * (2*d+k+3)) (W.lo-p) then .noGain
  else .undecided

def screen (d N k : ℕ) (p : ℚ) : Verdict := fixed.screen d N k p

def radius (N B : ℕ) := √((B : ℝ) / N)

theorem radius_unit {N B : ℕ} (h : B ≤ N) : radius N B ∈ Icc (0 : ℝ) 1 := by
  unfold radius
  exact ⟨sqrt_nonneg _,sqrt_le_one.mpr
    (div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _))⟩

theorem radius_sq (N : ℕ) [NeZero N] (B : ℕ) : (N : ℝ) * radius N B ^ 2 = B := by
  rw [radius,sq_sqrt (by positivity),mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr (NeZero.ne N))]

theorem clear_bound {N B : ℕ} [NeZero N] {v : ℚ} (ok : clear N B v) :
    B ≤ N ∧ radius N B ≤ (v : ℝ) := by
  rw [clear,decide_eq_true_eq] at ok
  have h : (B : ℝ) ≤ N * (v : ℝ)^2 := by exact_mod_cast ok.2.2
  exact ⟨ok.1,sqrt_le_iff.mpr ⟨(Rat.cast_pos.mpr ok.2.1).le,
    (div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N)).mpr h⟩⟩

theorem Window.false_gain (W : Window) {n : Noise} {d N k : ℕ} [NeZero N] {v : ℚ} (h : ¬ Helps n)
    (bad : ¬ (W.screen d N k v).valid n) :
    4 * (k+2) ≤ N ∧ radius N (4 * (k+2)) ≤ (v : ℝ) - n.p := by
  unfold Window.screen at bad
  split at bad
  · rename_i yes
    obtain ⟨le,r⟩ := clear_bound yes
    rw [Rat.cast_sub] at r
    have top := le_of_not_gt (mt (helps_iff n).mpr h)
    exact ⟨le,by linarith only [r,top,W.valid.2]⟩
  split at bad
  · exact (bad h).elim
  exact (bad trivial).elim

theorem Window.false_stop (W : Window) {n : Noise} {d N k : ℕ} [NeZero N] {v : ℚ} (h : Helps n)
    (bad : ¬ (W.screen d N k v).valid n) :
    9 * (2*d+k+3) ≤ N ∧ radius N (9 * (2*d+k+3)) ≤ n.p - v := by
  unfold Window.screen at bad
  split at bad
  · exact (bad h).elim
  split at bad
  · rename_i yes
    obtain ⟨le,r⟩ := clear_bound yes
    rw [Rat.cast_sub] at r
    exact ⟨le,by linarith only [r,(helps_iff n).mp h,W.valid.1]⟩
  exact (bad trivial).elim

theorem false_gain {n : Noise} {d N k : ℕ} [NeZero N] {v : ℚ} (h : ¬ Helps n)
    (bad : ¬ (screen d N k v).valid n) :
    4 * (k+2) ≤ N ∧ radius N (4 * (k+2)) ≤ (v : ℝ) - n.p :=
  fixed.false_gain h bad

theorem false_stop {n : Noise} {d N k : ℕ} [NeZero N] {v : ℚ} (h : Helps n)
    (bad : ¬ (screen d N k v).valid n) :
    9 * (2*d+k+3) ≤ N ∧ radius N (9 * (2*d+k+3)) ≤ n.p - v :=
  fixed.false_stop h bad

private theorem two : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]

theorem gain_price (N : ℕ) [NeZero N] (k : ℕ) :
    4 * exp (-(N : ℝ) * radius N (4 * (k+2)) ^ 2 / 4) ≤ 1 / 2^k := by
  rw [neg_mul,radius_sq]
  push_cast
  rw [show -(4 * ((k : ℝ) + 2)) / 4 = -((k : ℝ) + 2) by ring,exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two (k+2)
  rw [← exp_nat_mul,pow_add] at h
  push_cast at h
  rw [mul_one] at h
  linarith only [h]

theorem stop_price (d N k : ℕ) [NeZero N] :
    6 * 4^d * exp (-(N : ℝ) * radius N (9 * (2*d+k+3)) ^ 2 / 9) ≤ 1 / 2^k := by
  rw [neg_mul,radius_sq]
  push_cast
  let u := 2 * (d : ℝ) + k + 3
  rw [show -(9 * (2 * (d : ℝ) + k + 3)) / 9 = -u by unfold u; ring,exp_neg,
    ← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two (2*d+k+3)
  rw [← exp_nat_mul,pow_add,pow_add,pow_mul] at h
  push_cast at h
  unfold u
  norm_num at h
  exact le_trans (by linarith only [show 0 ≤ (4 : ℝ)^d * 2^k by positivity]) h

end Rati.Condensation.NoisyParity.Refined.Fit
