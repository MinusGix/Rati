/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryHigh

/-!
# Finding a silent label above the common binary crossing

Either entropy controls the probability of a label directly, or a
strict singleton saving gives the required surprise bound. The
gain estimate then controls its entire complement.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {E S : Type} [Fintype E]
    {ρ : Law E} {proj : E → World Bool Bool} {s : E → S}

theorem cap (high : crossing.p ≤ n.p) : value n < 0.22 := by
  have h : value n ≤ value crossing := by
    rcases high.eq_or_lt with e|u
    · rw [Anchor.critical,Anchor.gate,e]
      exact (mem n).2
    exact (Priority.Diagonal.value_falls le_rfl u).le
  rw [Anchor.critical,Anchor.gate] at h
  linarith only [h,Anchor.start.window.entropy.2]

/-- A single surprise bound suitable for both arguments. -/
theorem surprise (high : crossing.p ≤ n.p) (push : ρ.Push (law n μ μ) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n) (heavy : Rise.Heavy n ρ s) :
    ∃ w, -log (ρ.mass s (s w)) ≤ min 0.44 (2 * Weak.information n) := by
  rcases le_total (min 0.44 (2 * Weak.information n)) (binEntropy n.p) with le|le
  · rw [objective,max_le_iff,max_le_iff] at cheap
    have i : value n < Weak.information n := value_lt_info n
    obtain ⟨w,h⟩ := common_label_of_le push s le (by
      rw [lt_min_iff]
      constructor <;> linarith only [cheap.1.1,cheap.1.2,cap high,i])
    exact ⟨w,h.le⟩
  obtain ⟨w,d⟩ := heavy
  have l := (le_log_iff_exp_le (ρ.mass_pos s w)).mpr d
  exact ⟨w,le_trans (by linarith only [l]) le⟩

private theorem prices (range : n.p ∈ Icc (0.16 : ℝ) 0.3) :
    2 * (log 2 - binEntropy n.p) ≤ 0.5777 ∧
    binEntropy ((1 - n.p) / 2) - binEntropy n.p ≤ 0.5777 * ((1 - n.p) / 2) := by
  have k := GainWindow.line 0.16 0.3 0.359 0.5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n.p (by norm_num at range ⊢; exact range)
  have u := entropy_range (p := 0.42) (l := 0) (u := 0.6804)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a := binEntropy_strictMonoOn.monotoneOn
    (show (1-n.p)/2 ∈ Icc (0 : ℝ) 2⁻¹ from
      ⟨by linarith only [range.2],by linarith only [n.pos]⟩)
    (show (0.42 : ℝ) ∈ Icc 0 2⁻¹ by norm_num) (by linarith only [range.1])
  norm_num at k u a
  constructor <;> linarith only [k,u.2,a,ln_two.2,range.1]

theorem frequent (high : crossing.p ≤ n.p) (range : n.p ∈ Icc (0.16 : ℝ) 0.3)
    (push : ρ.Push (law n μ μ) proj) (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n)
    {w : E} (low : -log (ρ.mass s (s w)) ≤ 0.44) : 1 - ρ.mass s (s w) ≤ 0.31 := by
  rw [objective,max_le_iff,max_le_iff] at cheap
  exact (Rise.concentrate push low (by linarith only [cheap.1.1,cheap.1.2,cap high])
    (prices range).1 (prices range).2).1

end Rati.Condensation.NoisyParity.Masks.Binary
