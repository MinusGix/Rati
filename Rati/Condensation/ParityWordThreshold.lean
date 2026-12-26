/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordSilence
import Rati.Condensation.ParityCorrelation

/-!
# A narrow interval for the end of silence
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak
variable (n : Noise) {k : ℕ}

private theorem relative (k : ℕ) :
    spread n k - 1 ≤ spread n k * ((k : ℝ)*corr n) := by
  have h := one_add_mul_le_pow
    (show -2 ≤ -corr n by linarith only [corr_lt n]) k
  have p : 0 < 1+corr n := by linarith only [corr_pos n]
  have t := mul_le_mul_of_nonneg_left h (pow_pos p k).le
  rw [← mul_pow] at t
  have a := pow_le_one₀ (show 0 ≤ (1+corr n)*(1+ -corr n) from
    mul_nonneg p.le (by linarith only [corr_lt n]))
    (show (1+corr n)*(1+ -corr n) ≤ 1 by linarith only [sq_nonneg (corr n)]) (n := k)
  unfold spread
  linarith only [t,a]

/-- The error bound depends only on the word length and the least
marginal probability. For a word without masks use m = 2⁻ᵏ. -/
def slack (k : ℕ) (m : ℝ) :=
  let u := √(2*k*binEntropy m)
  √u + u + 3 * binEntropy m

private theorem spread_bound (k : ℕ) {u : ℝ} (le : k * corr n ≤ u) :
    spread n k * (1-√u-u) ≤ 1-√(spread n k - 1) := by
  have h := spread_one n k
  have p := zero_le_one.trans h
  have a := (relative n k).trans (mul_le_mul_of_nonneg_left le p)
  have b : 0 ≤ u := le_trans (mul_nonneg (Nat.cast_nonneg _) (corr_pos n).le) le
  have root : √(spread n k - 1) ≤ spread n k * √u := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt b]
    exact a.trans (mul_le_mul_of_nonneg_right (by nlinarith only [h]) b)
  linarith only [a,root]

/-- A noise-independent sufficient margin. If the information budget
falls below this multiple of the entropy of one report, silence wins. -/
theorem quiet_of_slack {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (cheap : k * information n < (1 - slack k m) * binEntropy m) :
    Quiet n k m := by
  let u := √(2*k*binEntropy m)
  have p := binEntropy_pos hm.1 hm.2
  have a : k * information n ≤ binEntropy m := by
    apply cheap.le.trans
    apply mul_le_of_le_one_left p.le
    exact sub_le_self _ (by unfold slack; dsimp; positivity)
  have b : k * corr n ≤ u := by
    apply le_sqrt_of_sq_le
    linarith only [mul_le_mul_of_nonneg_left (info_lower n) (sq_nonneg (k : ℝ)),
      mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k)]
  have c : (1 + 3 * binEntropy m) * (k * information n) < (1-√u-u)*binEntropy m := by
    change k * information n < (1-(√u+u+3*binEntropy m))*binEntropy m at cheap
    linarith only [cheap,mul_le_mul_of_nonneg_left a p.le]
  have h := spread_bound n k b
  rw [Quiet,mul_assoc]
  refine (mul_lt_mul_of_pos_left c (zero_lt_one.trans_le (spread_one n k))).trans_le ?_
  rw [← mul_assoc,mul_comm (binEntropy m)]
  exact mul_le_mul_of_nonneg_right h p.le

/-- The first strict improvement is confined to a relative interval
of width at most slack around the one-word entropy. -/
theorem bracket (hk : 0 < k) :
    (k * information n < (1 - slack k (wordMass k)) * binEntropy (wordMass k) →
      blockValue (square n) read k = k * information n) ∧
    (binEntropy (wordMass k) ≤ k * information n →
      blockValue (square n) read k < k * information n) :=
  ⟨fun cheap => no_gain n hk (quiet_of_slack n (mass_range hk) cheap),gain n hk⟩

end Rati.Condensation.NoisyParity.Words.Silence
