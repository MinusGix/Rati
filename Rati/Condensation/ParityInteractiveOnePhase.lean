/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneSwitch
import Rati.Condensation.ParityParallelExposure
import Rati.Condensation.ParityDialogueSwitch

/-!
# The exact onset of improvement with a single public message
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable {n : Noise} {q : ℝ}

private theorem small : mark switchNoise ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨(mark_mem _).1.le,by linarith only [mark_cap]⟩

theorem below (lo : n.p < switchNoise.p) :
    binEntropy n.p < side n.p (mark n) := by
  have g := Parallel.spread small lo
  have b : binEntropy n.p < side n.p (mark switchNoise) := by linarith only [g,switch_eq]
  have h := left_between n zero_le_one small.1 (mark_strict lo) (mark_mem n).2
  rwa [left_zero,left_zero,left_zero,side_one,min_eq_right b.le] at h

theorem above (hi : switchNoise.p < n.p) :
    side n.p (mark n) < binEntropy n.p := by
  have g := Parallel.spread small hi
  have k := mark_strict hi
  have b := side_rises n ⟨(mark_mem n).1.le,k.le.trans small.2⟩ small k
  linarith only [b,g,switch_eq]

theorem before (lo : n.p ≤ switchNoise.p) : Interactive.price n 1 = binEntropy n.p := by
  rw [formula,min_eq_left]
  rcases lo.eq_or_lt with h|h
  · rw [Noise.p_injective h,switch_eq]
  exact (below h).le

theorem after (hi : switchNoise.p ≤ n.p) : Interactive.price n 1 = side n.p (mark n) := by
  rw [formula,min_eq_right]
  rcases hi.eq_or_lt with h|h
  · rw [← Noise.p_injective h,switch_eq]
  exact (above h).le

/-- Exactly the optimal single-mark rates. At equality the full
bit and a rare mark have the same worst excess. -/
theorem rates (h : q ∈ Icc (0 : ℝ) 1) :
    cost n q = Interactive.price n 1 ↔
      (n.p ≤ switchNoise.p ∧ q = 1) ∨ (switchNoise.p ≤ n.p ∧ q = mark n) := by
  constructor
  · intro e
    by_cases k : q = 1
    · refine Or.inl ⟨?_,k⟩
      by_contra! up
      rw [k,bit,after up.le] at e
      exact (above up).ne e.symm
    have p : q = mark n := by
      by_contra t
      rw [formula] at e
      exact (strict n ⟨h.1,lt_of_le_of_ne h.2 k⟩ t).ne e.symm
    refine Or.inr ⟨?_,p⟩
    by_contra! down
    rw [p,mark_cost,before down.le] at e
    exact (below down).ne e.symm
  rintro (⟨lo,rfl⟩|⟨hi,rfl⟩)
  · rw [bit,before lo]
  rw [mark_cost,after hi]

/-- With no masks a single message can reveal one bit or be
constant. Independent masks improve on this exactly above the switch. -/
theorem helps_iff :
    Interactive.price n 1 < Parallel.plain n ↔ switchNoise.p < n.p := by
  constructor
  · intro h
    by_contra! l
    rw [before l] at h
    exact h.not_ge (min_le_left _ _)
  intro h
  exact lt_min ((after h.le).trans_lt (above h)) ((gain n).trans_eq (silence n))

theorem unique (h : side n.p (mark n) = binEntropy n.p) : n = switchNoise := by
  rcases lt_trichotomy n.p switchNoise.p with l|e|r
  · exact False.elim ((below l).ne h.symm)
  · exact Noise.p_injective e
  exact False.elim ((above r).ne h)

theorem order : Dialogue.switchNoise.p < switchNoise.p ∧ switchNoise.p < Parallel.pivot.p := by
  constructor
  · exact Dialogue.switch_bracket.2.trans (lt_trans
      (show (Dialogue.highP:ℝ) < lowP by norm_num [Dialogue.highP,lowP]) bracket.1)
  by_contra! e
  have k := gain switchNoise
  rw [before le_rfl,silence,Weak.information] at k
  linarith only [k,flip_le e,pivot_eq]

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
