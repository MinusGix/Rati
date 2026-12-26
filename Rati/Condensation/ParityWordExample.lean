/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordMask
import Rati.Condensation.ParityWordBand

/-!
# First improvements at lengths 19, 18 and 10 on the same bit source
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak

/-- Two fair parities disagree in 499 out of 1000 trials in expectation. -/
def demo : Noise := ⟨0.499,by norm_num,by norm_num⟩

private theorem demo_info :
    0.000002 ≤ information demo ∧ information demo ≤ 0.0000021 := by
  have c : corr demo = 0.002 := by norm_num [corr,demo]
  have h : High demo := by rw [High,c]; norm_num
  constructor <;> linarith only [info_lower demo,h.info,congrArg (· ^ 2) c]

private theorem demo_m :
    0.000051 ≤ binEntropy (wordMass 18) ∧ binEntropy (wordMass 18) ≤ 0.000052 := by
  obtain ⟨a,b⟩ := entropy_bounds (k := 18) (by decide)
  norm_num [wordMass] at a b ⊢
  constructor <;> linarith only [a,b,ln_two.1,ln_two.2]

private theorem demo_quiet {k : ℕ} (hk : k ≤ 18) : Quiet demo k (wordMass 18) := by
  have cap : spread demo k ≤ 1.04 := by
    have z : 1 ≤ 1+corr demo := le_add_of_nonneg_right (corr_pos demo).le
    refine (pow_le_pow_right₀ z hk).trans ?_
    norm_num [corr,demo]
  have t : √(spread demo k-1) ≤ 0.2 :=
    (sqrt_le_left (by norm_num)).mpr (by linarith only [cap])
  have hi := mul_le_mul (show (k : ℝ) ≤ 18 by exact_mod_cast hk) demo_info.2
    (info_pos demo).le (by norm_num)
  have a := mul_le_mul cap (show 1 + 3 * binEntropy (wordMass 18) ≤ 1.000156 by
    linarith only [demo_m.2]) (by linarith only [demo_m.1]) (by norm_num)
  have b := mul_le_mul a hi (mul_nonneg (Nat.cast_nonneg k) (info_pos demo).le)
    (by norm_num)
  have d := mul_le_mul_of_nonneg_left t (show 0 ≤ binEntropy (wordMass 18) by
    linarith only [demo_m.1])
  unfold Quiet
  linarith only [b,d,demo_m.1]

private theorem demo_upper {k j : ℕ} (hk : 10 ≤ k) (hj : 19 ≤ j) (c : 20 ≤ j ∨ 18 ≤ k) :
    binEntropy (wordMass j) ≤ k * information demo := by
  have decreasing {d : ℕ} (hd : 0 < d) (le : d ≤ j) :
      binEntropy (wordMass j) ≤ binEntropy (wordMass d) := by
    have h {n : ℕ} (hn : 0 < n) : wordMass n ∈ Icc (0 : ℝ) 2⁻¹ :=
      ⟨(mass_range hn).1.le,(pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num) hn).trans_eq (by norm_num)⟩
    exact binEntropy_strictMonoOn.monotoneOn (h (hd.trans_le le)) (h hd)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) le)
  have low := mul_le_mul_of_nonneg_left demo_info.1 (Nat.cast_nonneg k)
  by_cases a : 18 ≤ k
  · have b := (decreasing (by decide) hj).trans (entropy_bounds (k := 19) (by decide)).2
    norm_num [wordMass] at b ⊢
    linarith only [b,low,ln_two.2,show (18:ℝ) ≤ k by exact_mod_cast a]
  have b := (decreasing (d := 20) (by decide) (by omega)).trans
    (entropy_bounds (k := 20) (by decide)).2
  norm_num [wordMass] at b ⊢
  linarith only [b,low,ln_two.2,show (10:ℝ) ≤ k by exact_mod_cast hk]

private theorem mass_anti {k b : ℕ} (h : k ≤ b) : wordMass b ≤ wordMass k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The complete comparison for every length, with no private masks. -/
theorem no_masks (k : ℕ) :
    blockValue (square demo) read k < k * information demo ↔ 19 ≤ k := by
  rcases lt_or_ge k 19 with low|high
  · have cap : k ≤ 18 := by omega
    have h : blockValue (square demo) read k = k * information demo := by
      rw [← price,blockValue]
      apply best_eq_info _ _ (density demo k) (spread_one demo k) (mass_range (k := 18) (by decide))
      · intro i e
        rw [word_mass]
        exact mass_anti cap
      rw [price]
      exact demo_quiet cap
    simp [h,low.not_ge]
  exact iff_of_true (gain demo (by omega) (demo_upper (by omega) high (by omega))) high

/-- Each reader gets b independent fair bits for a word of length k. -/
def fairBits (b k : ℕ) :=
  value demo (uniform (Fin b → Bool)) (uniform (Fin b → Bool)) k

private theorem fair_atom {b : ℕ} (u : Fin b → Bool) :
    (uniform (Fin b → Bool)).p u = wordMass b := by
  simp [uniform,ProbDist.uniform_apply,wordMass,one_div]

private theorem short {b k : ℕ} (h : k + b ≤ 18) :
    fairBits b k = k * information demo := by
  have a (u : Fin b → Bool) :
      wordMass 18 ≤ wordMass k * (uniform (Fin b → Bool)).p u := by
    rw [fair_atom,show wordMass k * wordMass b = wordMass (k + b) by rw [wordMass,wordMass,
      wordMass,pow_add]]
    exact mass_anti h
  exact masked_quiet demo _ _ (mass_range (by decide)) a a (demo_quiet (by omega))

private theorem long {b k : ℕ} (a : 10 ≤ k) (h : 19 ≤ k + b) (c : 20 ≤ k + b ∨ 18 ≤ k) :
    fairBits b k < k * information demo := by
  let z := fun _ : Fin b => false
  apply masked_gain demo _ _ (by omega) z z false
  rw [ite_eq_right Bool.false_ne_true,fair_atom]
  rw [show wordMass k * wordMass b = wordMass (k + b) by
    rw [wordMass,wordMass,wordMass,pow_add]]
  exact demo_upper a h c

theorem one_fair_bit (k : ℕ) :
    fairBits 1 k < k * information demo ↔ 18 ≤ k := by
  rcases lt_or_ge k 18 with low|high
  · rw [short (by omega)]
    exact iff_of_false (lt_irrefl _) low.not_ge
  exact iff_of_true (long (by omega) (by omega) (by omega)) high

theorem fair_bit_per_position (k : ℕ) :
    fairBits k k < k * information demo ↔ 10 ≤ k := by
  rcases lt_or_ge k 10 with low|high
  · rw [short (by omega)]
    exact iff_of_false (lt_irrefl _) low.not_ge
  exact iff_of_true (long high (by omega) (by omega)) high

end Rati.Condensation.NoisyParity.Words.Silence
