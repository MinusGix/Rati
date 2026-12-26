/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordThreshold

/-!
# A second-order threshold for leaving silence
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak
variable {k : ℕ}

/-- The contribution of the more probable alternative differs
from m by at most m². -/
theorem small_entropy {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    m * (1 - log m - m) ≤ binEntropy m ∧ binEntropy m ≤ m * (1 - log m) := by
  have a := sub_pos.mpr hm.2
  have b := mul_log_lower a
  have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos a) a.le
  rw [binEntropy,log_inv,log_inv]
  constructor <;> linarith only [b,t]

theorem log_mass (k : ℕ) : log (wordMass k) = -(k*log 2) := by
  rw [wordMass,log_pow,one_div,log_inv,mul_neg]

theorem entropy_bounds (hk : 0 < k) :
    wordMass k * (k*log 2 + 1 - wordMass k) ≤ binEntropy (wordMass k) ∧
    binEntropy (wordMass k) ≤ wordMass k * (k*log 2 + 1) := by
  simpa only [log_mass,sub_neg_eq_add,add_comm (1 : ℝ)] using small_entropy (mass_range hk)

/-- The chance m of the least likely report sets the scale.
The critical value of this normalized budget is 1. -/
def normalized (n : Noise) (k : ℕ) (m : ℝ) := k * information n / m + log m

/-- Width of the interval left by the sufficient conditions for
an arbitrary minimum report probability. -/
def radius (k : ℕ) (m : ℝ) := m + (1-log m) * slack k m

theorem normalized_bounds (n : Noise) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    (normalized n k m < 1 - radius k m →
      k * information n < (1 - slack k m) * binEntropy m) ∧
    (1 ≤ normalized n k m → binEntropy m ≤ k * information n) := by
  have a := small_entropy hm
  have t : 0 ≤ slack k m := by
    have u := binEntropy_pos hm.1 hm.2
    unfold slack
    dsimp
    positivity
  rw [normalized,radius,← lt_sub_iff_add_lt,div_lt_iff₀ hm.1,← sub_le_iff_le_add,
    le_div_iff₀ hm.1]
  constructor <;> intro h
  · linarith only [a.1,h,mul_le_mul_of_nonneg_left a.2 t]
  linarith only [a.2,h]

/-- Error width in the unmasked criterion k(2ᵏ I − log 2). -/
def width (k : ℕ) := wordMass k + (k*log 2 + 1) * slack k (wordMass k)

def position (n : Noise) (k : ℕ) := k * ((2:ℝ)^k * information n - log 2)

theorem width_eq (k : ℕ) : width k = radius k (wordMass k) := by
  rw [width,radius,log_mass,sub_neg_eq_add,add_comm (1 : ℝ)]

theorem position_eq (n : Noise) (k : ℕ) : position n k = normalized n k (wordMass k) := by
  rw [position,normalized,log_mass,wordMass,one_div,inv_pow,div_inv_eq_mul]
  ring

theorem sharp_bracket (n : Noise) (hk : 0 < k) :
    (position n k < 1 - width k → blockValue (square n) read k = k * information n) ∧
    (1 ≤ position n k → blockValue (square n) read k < k * information n) := by
  rw [position_eq,width_eq]
  have a := normalized_bounds (k := k) n (mass_range hk)
  exact ⟨(bracket n hk).1 ∘ a.1,(bracket n hk).2 ∘ a.2⟩

end Rati.Condensation.NoisyParity.Words.Silence
