/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueMotion
import Rati.Condensation.ParityTrialCosts

/-!
# Matching the price of a full reply with a partial one
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise) {r : ℝ}

/-- The least mark with the same price as a full reply, at the
balanced first rate. The full reply itself is always an option. -/
def short := sInf {r ∈ Icc (0 : ℝ) 1 | Priority.left n.p (fullRate n) r = fullPrice n}

theorem short_least : IsLeast
    {r ∈ Icc (0 : ℝ) 1 | Priority.left n.p (fullRate n) r = fullPrice n} (short n) := by
  have h : IsCompact {r ∈ Icc (0 : ℝ) 1 | Priority.left n.p (fullRate n) r = fullPrice n} :=
    isCompact_Icc.inter_right (isClosed_eq (by unfold Priority.left; fun_prop) continuous_const)
  exact h.isLeast_sInf ⟨1,by simp,(full_eq n).symm⟩

theorem short_eq : Priority.left n.p (fullRate n) (short n) = fullPrice n :=
  (short_least n).1.2

theorem short_mem : short n ∈ Ioc (0 : ℝ) 1 := by
  have k := (short_least n).1.1
  refine ⟨k.1.lt_of_ne fun e => ?_,k.2⟩
  have a := short_eq n
  rw [← e,show Priority.left n.p (fullRate n) 0 = 0 by simp [Priority.left]] at a
  exact (full_pos n).ne a

theorem above_short (h : short n < r) (k : r < 1) :
    fullPrice n < Priority.left n.p (fullRate n) r := by
  have e := left_between n (full_unit n).2.le (short_mem n).1.le h k
  rwa [short_eq,← full_eq,min_self] at e

theorem short_unique (h : r ∈ Ico (0 : ℝ) 1)
    (eq : Priority.left n.p (fullRate n) r = fullPrice n) : r = short n := by
  have le := (short_least n).2 (show r ∈ _ from ⟨Ico_subset_Icc_self h,eq⟩)
  exact (le.eq_or_lt.resolve_right fun lt => (above_short n lt h.2).ne eq.symm).symm

theorem short_bound (h : r < 1) (a : Priority.left n.p (fullRate n) r ≤ fullPrice n) :
    r ≤ short n := le_of_not_gt fun lt => a.not_gt (above_short n lt h)

/-- Below noise 1/10 a half mark is already more expensive than
the whole reply. This keeps the early root on a compact interval. -/
private theorem half_reply (p : n.p ≤ 1 / 10) :
    fullPrice n < Priority.left n.p (fullRate n) (1/2) := by
  have ratio : 2 * binEntropy 0.1 < binEntropy 0.45 := by
    have h := Bracket.binary_spec (show (0.1 : ℚ) ∈ Ioo 0 1 by decide +kernel)
    have k := Bracket.binary_spec (show (0.45 : ℚ) ∈ Ioo 0 1 by decide +kernel)
    have e := (h.add h).lt k (by decide +kernel)
    norm_num at e
    linarith only [e]
  have a : binEntropy n.p ≤ binEntropy (0.1) :=
    binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith only [n.small]⟩
      (by norm_num) (by linarith only [p])
  have b : binEntropy 0.45 ≤ binEntropy ((1-n.p)*(1/2)) :=
    binEntropy_strictMonoOn.monotoneOn (by norm_num)
      ⟨by linarith only [p],by linarith only [n.pos]⟩ (by linarith only [p])
  have h := strictConcave_binEntropy.concaveOn.2
    (show n.p ∈ Icc (0:ℝ) 1 from ⟨n.pos.le,by linarith only [n.small]⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,mul_zero,add_zero,binEntropy_zero,mul_comm (1 / 2:ℝ) n.p] at h
  rw [full_eq,bit_reply,Priority.left]
  have k : binEntropy n.p < binEntropy ((1-n.p)*(1/2)) := by
    linarith only [a,b,ratio,entropy_pos n]
  linarith only [mul_pos (sub_pos.mpr (full_mem n).2) (sub_pos.mpr k),a,b,h,ratio]

theorem short_small (p : n.p ≤ 1 / 10) : short n ∈ Ioo (0 : ℝ) (1 / 2) := by
  have c : Continuous (Priority.left n.p (fullRate n)) := by unfold Priority.left; fun_prop
  have u : Priority.left n.p (fullRate n) 0 < fullPrice n := by
    simpa only [Priority.left,mul_zero,binEntropy_zero,add_zero,zero_div] using full_pos n
  obtain ⟨r,h,e⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1/2)
    c.continuousOn (show fullPrice n ∈ Ioo _ _ from ⟨u,half_reply n p⟩)
  rwa [short_unique n ⟨h.1.le,h.2.trans (by norm_num)⟩ e] at h

end Rati.Condensation.NoisyParity.Masks.Dialogue
