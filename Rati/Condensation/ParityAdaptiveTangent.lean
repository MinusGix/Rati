/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityAdaptiveCurve

/-!
# Bounding a fitted price by a line after adding entropy

For the entropy correction we only need differentiability at
interior points and a nonpositive second derivative. The line
may touch at a differentiable endpoint.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Distortion

/-- Remove the positive curvature of either empirical price. -/
def adjusted (f : ℝ → ℝ) (u : ℝ) := f u + 2 * binEntropy u

variable {r p u : ℝ} {f d : ℝ → ℝ}

theorem upper_line (cont : ContinuousOn f (Icc 0 r))
    (first : ∀ x ∈ Ioo 0 r, HasDerivAt f (d x) x)
    (second : ∀ x ∈ Ioo 0 r, ∃ v, HasDerivAt d v x ∧ v ≤ 0)
    (hp : p ∈ Icc 0 r) (at_p : HasDerivAt f (d p) p) (hu : u ∈ Icc 0 r) :
    f u ≤ f p + (u-p)*d p := by
  have down : AntitoneOn d (Ioo 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 r)
    · exact fun x h => (second x h).choose_spec.1.continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun x h => (second x h).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [isOpen_Ioo.interior_eq]
    intro x h
    obtain ⟨v,e,l⟩ := second x h
    exact e.deriv.trans_le l
  have conc : ConcaveOn ℝ (Icc 0 r) f := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) cont
    · rw [interior_Icc]
      exact fun x h => (first x h).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro a ha b hb le
    rw [(first a ha).deriv,(first b hb).deriv]
    exact down ha hb le
  rcases lt_trichotomy u p with l|e|l
  · have k := conc.le_slope_of_hasDerivAt hu hp l at_p
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr l)] at k
    linarith only [k]
  · simp [e]
  have k := conc.slope_le_of_hasDerivAt hp hu l at_p
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr l)] at k
  linarith only [k]

theorem odds_deriv (h : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt logOdds (-1 / (u * (1-u))) u := by
  have hu := h.1
  have v := sub_pos.mpr h.2
  have z := hasDerivAt_id' u
  refine (((z.const_sub 1).log v.ne').sub (z.log hu.ne')).congr_deriv ?_
  field_simp
  ring

theorem entropy_deriv (h : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt binEntropy (logOdds u) u :=
  hasDerivAt_binEntropy h.1.ne' h.2.ne

end Rati.Condensation.NoisyParity.Words.Adaptive
