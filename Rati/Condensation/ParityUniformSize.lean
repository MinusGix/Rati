/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFixedMasks

/-!
# The least useful uniform mask size

Two independent uniform masks of common size k can first help
within a narrow interval around the reciprocal mark scale. The
finite bounds also apply to two different alphabet sizes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Rati.Learning

variable {n : Noise} {U V : Type} [Fintype U] [Fintype V]

/-- The larger alphabet alone suffices, for any positive weights. -/
theorem save_of_card (weak : corr n ≤ 1 / 32) (μ : Law U) (ν : Law V)
    (large : 1 ≤ 2 * scale n * max (Fintype.card U : ℝ) (Fintype.card V : ℝ)) :
    CanSave n μ ν := by
  apply save_of_small weak
  by_contra! h
  have less {A : Type} [Fintype A] (α : Law A) (big : ∀ a, 2 * scale n < α.p a) :
      2 * scale n * (Fintype.card A : ℝ) < 1 := by
    have : Nonempty A := by by_contra! empty; simpa using α.p.sum_eq_one
    have b := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => big i)
    simpa [α.p.sum_eq_one,mul_comm] using b
  rw [mul_max_of_nonneg _ _ (by linarith [(scale_mem n).1])] at large
  exact (max_lt (less μ h.1) (less ν h.2)).not_ge large

theorem uniform_coarse [Nonempty U]
    (small : 2 * scale n * Fintype.card U ≤ 1 - 96 * information n) :
    Coarse n (uniform U) := by
  intro i
  simp only [uniform,ProbDist.uniform_apply,← div_eq_mul_inv]
  exact (le_div_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr small

/-- No uniform pair can help below the lower edge of the window,
regardless of the hidden seed, slot types or private encodings. -/
theorem uniform_necessary [Nonempty U] [Nonempty V] (weak : corr n ≤ 1 / 32)
    (help : CanSave n (uniform U) (uniform V)) :
    1 - 96 * information n <
      2 * scale n * max (Fintype.card U : ℝ) (Fintype.card V : ℝ) := by
  by_contra! small
  rw [mul_max_of_nonneg _ _ (by linarith [(scale_mem n).1]),max_le_iff] at small
  exact Coarse.no_saving (uniform_coarse small.1) (uniform_coarse small.2) weak help

/-- Sizes of two independent, identically distributed uniform masks
which can improve strictly on the fair binary value. -/
def savingSizes (n : Noise) : Set ℕ :=
  {k | ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U), Fintype.card U = k ∧
    CanSave n (uniform U) (uniform U)}

/-- Least useful uniform size. Use with `uniformSize_mem` in the weak regime. -/
def uniformSize (n : Noise) := sInf (savingSizes n)

theorem uniform_sufficient (weak : corr n ≤ 1 / 32) {k : ℕ}
    (large : 1 ≤ 2 * scale n * k) : k ∈ savingSizes n := by
  have pos : 0 < k := by
    by_contra! neg
    rw [Nat.eq_zero_of_le_zero neg] at large
    norm_num at large
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp pos
  refine ⟨Fin k,inferInstance,inferInstance,Fintype.card_fin _,save_of_card weak _ _ ?_⟩
  simpa only [Fintype.card_fin,max_self] using large

theorem uniform_ceil (weak : corr n ≤ 1 / 32) :
    ⌈1 / (2 * scale n)⌉₊ ∈ savingSizes n := by
  apply uniform_sufficient weak
  rw [mul_comm]
  exact (div_le_iff₀ (by linarith [(scale_mem n).1])).mp (Nat.le_ceil _)

theorem uniformSize_mem (weak : corr n ≤ 1 / 32) : uniformSize n ∈ savingSizes n :=
  Nat.sInf_mem ⟨_,uniform_ceil weak⟩

/-- Explicit bounds keep the integer rounding error separate from
the loss in the converse. -/
theorem uniformSize_bounds (weak : corr n ≤ 1 / 32) :
    1 - 96 * information n < 2 * scale n * uniformSize n ∧
      2 * scale n * uniformSize n < 1 + 2 * scale n := by
  constructor
  · obtain ⟨U,_,_,e,h⟩ := uniformSize_mem weak
    simpa only [max_self,e] using uniform_necessary weak h
  have pos : 0 < 2 * scale n := by linarith [(scale_mem n).1]
  have up : uniformSize n ≤ ⌈1 / (2 * scale n)⌉₊ := Nat.sInf_le (uniform_ceil weak)
  have b : (uniformSize n : ℝ) < 1 / (2 * scale n) + 1 :=
    (Nat.cast_le.mpr up).trans_lt (Nat.ceil_lt_add_one (by positivity))
  have g := (lt_div_iff₀ pos).mp (sub_lt_iff_lt_add.mpr b)
  linarith only [g]

end Rati.Condensation.NoisyParity.Masks.Weak
