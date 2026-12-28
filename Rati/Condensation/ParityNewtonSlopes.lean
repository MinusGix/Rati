/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonBox

/-!
# Coarse bounds for the rational entropy slopes

Only a few fixed rational comparisons are needed. Apply the logarithm
bounds to a ratio so that one comparison covers two slopes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

namespace Box

variable {b : ℕ} {x y : ℚ}

private theorem ratio (hb : unitError b ≤ 0.01) (hx : (0 : ℝ) < x) (hy : (0 : ℝ) < y)
    {l r c d : ℚ} (hl : 0 < l) (hr : 0 < r)
    (lo : (l : ℝ) * x ≤ y) (hi : (y : ℝ) ≤ r * x)
    (test : c + 0.02 ≤ -(ln r).hi ∧ -(ln l).lo + 0.02 ≤ d) :
    ((logBits b x : ℝ) - logBits b y) ∈ Icc (c : ℝ) d := by
  have l₀ := (ln_spec hl).1.trans (log_le_log (Rat.cast_pos.mpr hl) ((le_div_iff₀ hx).mpr lo))
  have r₀ := (log_le_log (div_pos hy hx) ((div_le_iff₀ hx).mpr hi)).trans (ln_spec hr).2
  rw [log_div hy.ne' hx.ne'] at l₀ r₀
  have le₁ := (Rat.cast_le (K := ℝ)).mpr test.1
  have le₂ := (Rat.cast_le (K := ℝ)).mpr test.2
  norm_num only [Rat.cast_add, Rat.cast_neg, Rat.cast_ofScientific] at le₁ le₂
  have a := abs_le.mp ((logBits_error b (Rat.cast_pos.mp hx)).trans hb)
  have e := abs_le.mp ((logBits_error b (Rat.cast_pos.mp hy)).trans hb)
  exact ⟨by linarith only [a.1,e.2,le₁,r₀],by linarith only [a.2,e.1,le₂,l₀]⟩

theorem base_slope (hb : unitError b ≤ 0.01) (h : (x : ℝ) ∈ Icc (0.15 : ℝ) 0.16) :
    (binarySlope b x : ℝ) ∈ Icc (1.5 : ℝ) 2 := by
  have k := ratio (x := 1-x) (y := x) (c := 1.5) (d := 2) (l := 1/6) (r := 1/5) hb
    (by push_cast; linarith only [h.2]) (by linarith only [h.1]) (by norm_num) (by norm_num)
    (by push_cast; linarith only [h.1]) (by push_cast; linarith only [h.2]) (by decide +kernel)
  norm_num [binarySlope] at k ⊢
  exact k

theorem rare_slope (hb : unitError b ≤ 0.01) (h : (x : ℝ) ∈ Icc (0.018 : ℝ) 0.024) :
    (binarySlope b x : ℝ) ∈ Icc (3 : ℝ) 4.5 := by
  have k := ratio (x := 1-x) (y := x) (c := 3) (d := 4.5) (l := 1/55) (r := 1/40) hb
    (by push_cast; linarith only [h.2]) (by linarith only [h.1]) (by norm_num) (by norm_num)
    (by push_cast; linarith only [h.1]) (by push_cast; linarith only [h.2]) (by decide +kernel)
  norm_num [binarySlope] at k ⊢
  exact k

theorem common_slope (hb : unitError b ≤ 0.01) (h : (x : ℝ) ∈ Icc (0.10 : ℝ) 0.13) :
    (binarySlope b x : ℝ) ∈ Icc (1.5 : ℝ) 3 := by
  have k := ratio (x := 1-x) (y := x) (c := 1.5) (d := 3) (l := 1/10) (r := 1/5) hb
    (by push_cast; linarith only [h.2]) (by linarith only [h.1]) (by norm_num) (by norm_num)
    (by push_cast; linarith only [h.1]) (by push_cast; linarith only [h.2]) (by decide +kernel)
  norm_num [binarySlope] at k ⊢
  exact k

theorem msg_slope (hb : unitError b ≤ 0.01) (h : (x : ℝ) ∈ Icc (0.85 : ℝ) 0.9)
    (t : (y : ℝ) ∈ Icc (0.06 : ℝ) 0.07) :
    ((logBits b x : ℝ) - logBits b y) ∈ Icc (2 : ℝ) 3 := by
  have k := ratio (x := x) (y := y) (c := 2) (d := 3) (l := 1/16) (r := 1/12) hb
    (by linarith only [h.1]) (by linarith only [t.1]) (by norm_num) (by norm_num)
    (by push_cast; linarith only [h.2,t.1]) (by push_cast; linarith only [h.1,t.2])
    (by decide +kernel)
  simpa using k

private theorem atom_nonneg (hb : unitError b ≤ 0.01) (h : (x : ℝ) ∈ Icc (0.01 : ℝ) 0.99) :
    (0 : ℝ) ≤ atomBits b x := by
  have hp : (0 : ℝ) < x := by linarith only [h.1]
  have hl := (abs_le.mp ((logBits_error b (Rat.cast_pos.mp hp)).trans hb)).2
  rw [atomBits,Rat.cast_mul,Rat.cast_neg]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hp])
    (by linarith only [hl,h.2,log_le_sub_one_of_pos hp])

theorem common_entropy (hb : unitError b ≤ 0.01) (h : (x : ℝ) ∈ Icc (0.10 : ℝ) 0.13) :
    (binaryBits b x : ℝ) ∈ Icc (0 : ℝ) 5 := by
  have h₁ : x ∈ Icc (0 : ℚ) 1 := by
    constructor <;> apply (Rat.cast_le (K := ℝ)).mp <;> push_cast <;> linarith only [h.1,h.2]
  have hl := (abs_le.mp ((binaryBits_error b h₁).trans hb)).2
  constructor
  · rw [binaryBits,Rat.cast_add]
    exact add_nonneg (atom_nonneg hb (widen h))
      (atom_nonneg hb (by push_cast; exact widen (flip h)))
  have k : binEntropy x ≤ log 2 := binEntropy_le_log_two
  linarith only [hl,k,log_le_sub_one_of_pos (two_pos (α := ℝ))]

end Box

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
