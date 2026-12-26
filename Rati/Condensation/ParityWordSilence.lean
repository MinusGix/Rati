/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SingleAnnouncement
import Rati.Condensation.WordDensity
import Rati.Condensation.ParityBlockFace
import Rati.Condensation.ParityWeakSignal

/-!
# When unmasked words first improve on a silent shared record
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak

/-- Probability of any particular word at a single reader. -/
def wordMass (k : ℕ) := (1/2 : ℝ)^k

/-- Worst joint to independent likelihood ratio of a pair of words. -/
def spread (n : Noise) (k : ℕ) := (1+corr n)^k

/-- The silence test for minimum report probability m. -/
def Quiet (n : Noise) (k : ℕ) (m : ℝ) : Prop :=
  spread n k * (1 + 3 * binEntropy m) * (k * information n) <
    binEntropy m * (1 - √(spread n k - 1))

variable (n : Noise) {k : ℕ}

theorem mass_range (hk : 0 < k) : wordMass k ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold wordMass; positivity,pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'⟩

theorem spread_one (k : ℕ) : 1 ≤ spread n k :=
  one_le_pow₀ (le_add_of_nonneg_right (corr_pos n).le)

theorem spread_gt (hk : 0 < k) : 1 < spread n k :=
  one_lt_pow₀ (lt_add_of_pos_right 1 (corr_pos n)) hk.ne'

private theorem fair_mass (i b : Bool) : (square n).mass (read i) b = 1/2 := by
  cases i <;> cases b <;>
    norm_num [Law.mass,square,read,cell,Fintype.sum_prod_type] <;> ring

theorem word_mass (i : Bool) (a : Fin k → Bool) :
    ((square n).iid k).mass (words k read i) a = wordMass k := by
  simp [words,Law.iid_mass,fair_mass,wordMass]

theorem density (k : ℕ) :
    ((square n).iid k).DensityBound (words k read false) (words k read true) (spread n k) := by
  have h : (square n).DensityBound (read false) (read true) (1+corr n) := by
    intro i j
    rw [fair_mass,fair_mass,show (fun v => (read false v,read true v)) = id from rfl,
      (square n).push_id]
    change cell n i j ≤ _
    unfold cell corr
    split <;> linarith only [n.small]
  exact h.iid k

def zeros (k : ℕ) : Fin k → Bool × Bool := fun _ => (false,false)

/-- The completely agreeing words attain the likelihood ratio. -/
theorem density_at_zeros (k : ℕ) (i : Bool) :
    ((square n).iid k).mass (fun w => (words k read i w, words k read (!i) w))
      (words k read i (zeros k), words k read (!i) (zeros k)) =
        spread n k * wordMass k * wordMass k := by
  have e : (square n).mass (fun a => (read i a,read (!i) a)) (false,false) =
      (1+corr n)*(1/2)*(1/2) := by
    cases i <;> norm_num [Law.mass,square,cell,read,corr,Fintype.sum_prod_type] <;> ring
  have z (j : Bool) : words k read j (zeros k) = fun _ => false := by
    cases j <;> rfl
  rw [z,z,words,words,Law.pair_word_mass]
  simp [e,spread,wordMass,mul_pow]

theorem price (k : ℕ) : info ((square n).iid k) (words k read) = k * information n := by
  rw [info_words,square_info,information]

/-- Below this test the optimum, including finite extensions, is silence. -/
theorem no_gain (hk : 0 < k) (q : Quiet n k (wordMass k)) :
    blockValue (square n) read k = k * information n := by
  rw [← price,blockValue]
  exact best_eq_info _ _ (density n k) (spread_one n k) (mass_range hk)
    (fun _ _ => (word_mass n _ _).ge) (by rw [price]; exact q)

/-- Mark just one word at the first reader to improve on silence. -/
theorem gain (hk : 0 < k) (cheap : binEntropy (wordMass k) ≤ k * information n) :
    blockValue (square n) read k < k * information n := by
  rw [← price,blockValue]
  apply best_lt_info_of_report (i := false) (e := zeros k)
  · rw [price,word_mass]
    exact cheap
  rw [density_at_zeros,word_mass,word_mass]
  have p := (mass_range hk).1
  exact (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left p (spread_gt n hk)) p).ne'

end Rati.Condensation.NoisyParity.Words.Silence
