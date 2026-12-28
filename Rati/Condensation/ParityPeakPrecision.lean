/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonConvergence

/-!
# A rational enclosure at any requested width

A single iteration supplies the location, the two marks, and the peak
value. The height can cost one more bit than a coordinate. Reserve two
bits to turn all four error radii into widths.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

/-- Compute the peak value in nats using the same noise estimate. -/
def heightAt (n : ℕ) (p : ℚ) := binaryBits (2 * digits n) p / 2

def height (n : ℕ) := heightAt n (iterate n).p

theorem height_error (n : ℕ) :
    |binEntropy star.p / 2 - (height n : ℝ)| ≤ 2 * radius n := by
  have m := radius_bound n
  have fine : unitError (2 * digits n) ≤ 0.01 := by
    rw [working_error]
    exact (pow_le_pow_left₀ (unitError_pos _).le m 2).trans (by norm_num)
  have h : Nearby (2 * digits n) (radius n) (iterate n) target :=
    ⟨in_box (iterate_close n),target_box,iterate_close n,(working_error n).le,fine⟩
  have s := h.coeff.base
  have b := mul_le_mul_of_nonneg_left (noise_error n) (by linarith only [s.1] :
      (0 : ℝ) ≤ binarySlope (2 * digits n) (iterate n).p)
  have hp : 0 < radius n := unitError_pos _
  have a := b.trans (mul_le_mul_of_nonneg_right s.2 hp.le)
  rw [← abs_of_nonneg (by linarith only [s.1] :
    (0 : ℝ) ≤ binarySlope (2 * digits n) (iterate n).p), ← abs_mul] at a
  have e := h.base
  simp only [delta,target] at e
  rw [height, heightAt, Rat.cast_div, Rat.cast_ofNat]
  rw [abs_le] at a e ⊢
  constructor <;> linarith only [a.1,a.2,e.1,e.2,mul_le_mul_of_nonneg_right m hp.le,hp]

/-- Minimal iteration count allowing two guard bits. -/
def rounds (b : ℕ) := Nat.clog 2 ((b+22)/40)

theorem rounds_le_iff (b n : ℕ) : rounds b ≤ n ↔ b+2 ≤ digits n := by
  rw [rounds, Nat.clog_le_iff_le_pow one_lt_two, digits]
  omega

/-- An enclosure and a bound on its total width. -/
def Accurate (b : ℕ) (I : Bounds) (x : ℝ) :=
  Holds I x ∧ I.hi - I.lo ≤ 1 / 2^b

def around (n : ℕ) (x : ℚ) : Bounds := ⟨x - 2 / 2^digits n, x + 2 / 2^digits n⟩

theorem accurate {b : ℕ} {x : ℚ} {y : ℝ}
    (h : |y - x| ≤ 2 * radius (rounds b)) : Accurate b (around (rounds b) x) y := by
  rw [abs_le,radius,unitError,← mul_div_assoc,mul_one] at h
  constructor
  · simp only [Holds, around, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat]
    constructor <;> linarith only [h.1,h.2]
  have k := (rounds_le_iff b (rounds b)).mp le_rfl
  have i := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^(b+2))
    (pow_le_pow_right₀ one_le_two k)
  rw [pow_add] at i
  change x + 2 / 2^digits (rounds b) - (x - 2 / 2^digits (rounds b)) ≤ _
  rw [div_mul_eq_div_div, show (2 : ℚ)^2 = 4 by norm_num] at i
  rw [show (2 : ℚ) / 2^digits (rounds b) = 2 * (1 / 2^digits (rounds b)) by ring]
  linarith only [i]

structure Enclosure where
  p : Bounds
  q : Bounds
  r : Bounds
  value : Bounds

def enclose (b : ℕ) : Enclosure :=
  let n := rounds b
  let x := iterate n
  ⟨around n x.p,around n x.q,around n x.r,around n (heightAt n x.p)⟩

/-- All four intervals have width at most `2⁻ᵇ`. -/
theorem enclose_spec (b : ℕ) :
    Accurate b (enclose b).p star.p ∧ Accurate b (enclose b).q star.q ∧
    Accurate b (enclose b).r star.r ∧ Accurate b (enclose b).value (binEntropy star.p / 2) := by
  have w : radius (rounds b) ≤ 2 * radius (rounds b) :=
    le_mul_of_one_le_left (unitError_pos _).le one_le_two
  exact ⟨accurate ((noise_error _).trans w),accurate ((first_error _).trans w),
    accurate ((other_error _).trans w),accurate (height_error _)⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
