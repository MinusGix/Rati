/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicFactor
import Rati.Learning.TwoStateRisk

/-!
# Reading the binary decisions as bounds on two Bayes risks

Shift and rescale the prior so the agreement crossover maps
to zero. The entire effective interval then has length 1 - 2p.
The charge for a single guess is one plus twice its distance
from the band.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState Rati.Math

variable (n : Noise) {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
    (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ)
    {ε : ℝ}

def shift (t : ℝ) := (1 - n.p) * t - n.p / 2

theorem shift_left (t : ℝ) :
    (1 - n.p) * (t - agreementFlip n.p) = shift n t := by rw [shift,mul_sub,half_flip]

theorem shift_right (t : ℝ) :
    (1 - n.p) * (1 - t - agreementFlip n.p) = span n - shift n t := by
  unfold span shift
  linarith only [half_flip n]

theorem shift_weight (t : ℝ) :
    Tent.weight (room n) (span n) (shift n t) =
      max 1 (max (2 * (1 - n.p) * (1 - t)) (2 * (1 - n.p) * t)) := by
  unfold Tent.weight room span shift
  congr 2 <;> ring

theorem shift_range {x : ℝ} (b : x ∈ Icc 0 (span n)) :
    ∃ t ∈ Icc (0 : ℝ) 1, shift n t = x := by
  let t := (x + n.p / 2) / (1 - n.p)
  have a := b.2
  unfold span at a
  refine ⟨t,⟨div_nonneg (by linarith only [b.1,n.pos]) (mass_pos n).le,
    (div_le_one (mass_pos n)).mpr (by linarith only [a,n.pos])⟩,?_⟩
  rw [shift,show (1 - n.p) * t = _ from mul_div_cancel₀ _ (mass_pos n).ne',
    add_sub_cancel_right]

abbrev diff (t : ℝ) := gap (K.comp (common n)) (L.comp (common n)) t

omit [Nonempty Y] [Nonempty Z] in
theorem scaled_diff (t : ℝ) :
    (1 - n.p) * diff n K L t =
      risk K (span n) (shift n t) - risk L (span n) (shift n t) := by
  rw [diff,gap,curve_input,curve_input,mul_sub,← gain_scale _ _ _ _ (mass_pos n).le,
    ← gain_scale _ _ _ _ (mass_pos n).le,shift_left,shift_right,risk_gap]

omit [Nonempty Y] [Nonempty Z] in
theorem informative {t : ℝ} (h : 0 < diff n K L t) :
    shift n t ∈ Icc 0 (span n) := by
  have l : agreementFlip n.p < t ∧ t < 1 - agreementFlip n.p := by
    by_contra! e
    exact h.ne' (gap_outside K L (flip_range n) (or_iff_not_imp_left.mpr
      fun j => e (lt_of_not_ge j)))
  refine ⟨(shift_left n t) ▸ mul_nonneg (mass_pos n).le (sub_nonneg.mpr l.1.le),?_⟩
  rw [← sub_nonneg,← shift_right]
  exact mul_nonneg (mass_pos n).le (by linarith only [l.2])

abbrev binarySet := values n Bool (K.comp (bitChannel n)) (L.comp (bitChannel n))

theorem scale_bound (h : ε ∈ upperBounds (binarySet n K L)) {a t : ℝ}
    (v : t ∈ Icc 0 1) (p : 0 ≤ a) (q : a ≤ 1 - n.p)
    (x : a * t ≤ 1 / 2) (y : a * (1 - t) ≤ 1 / 2) :
    a * diff n K L t ≤ ε := by
  have u := h (guess_mem n (available n K) (available n L) v p q x y)
  rw [diagonal_readout,diagonal_readout] at u
  exact u

theorem risk_bound (h : ε ∈ upperBounds (binarySet n K L)) :
    Tent.Bound (room n) (span n) ε (risk K (span n)) (risk L (span n)) := by
  intro x b
  obtain ⟨t,v,rfl⟩ := shift_range n b
  let c := Tent.weight (room n) (span n) (shift n t)
  have a : 1 ≤ c := le_max_left _ _
  have l : 2 * (1 - n.p) * t ≤ c := by
    rw [show c = _ from shift_weight n t]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have r : 2 * (1 - n.p) * (1 - t) ≤ c := by
    rw [show c = _ from shift_weight n t]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have u := h (scaled n (available n K) (available n L) v a l r)
  rw [diagonal_readout,diagonal_readout,div_le_iff₀ (zero_lt_one.trans_le a),mul_comm ε] at u
  rwa [← scaled_diff]

end Rati.Condensation.NoisyParity.Words.Public
