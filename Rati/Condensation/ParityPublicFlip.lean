/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicGuarantee

/-!
# Flipping or erasing the public bit

Use the bit at two different noise levels. The first readout
flips it with probability u. The other erases it with probability
2v. The full decision gain has a simple linear formula.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState

variable (n : Noise) {u v : ℝ} (hu : u ∈ Icc 0 (1 / 2 : ℝ))
    (hv : v ∈ Icc 0 (1 / 2 : ℝ))

/-- Width of the interval of informative priors after multiplying
by the probability of agreement. -/
def span := 1 - 2 * n.p

/-- Length of either end cut off by the prior band, if positive. -/
def room := (1 - 3 * n.p) / 2

theorem span_pos : 0 < span n := by unfold span; linarith only [n.small]

theorem mass_pos : 0 < 1 - n.p := by linarith only [n.small]

theorem room_le : 2 * room n ≤ span n := by unfold room span; linarith only [n.pos]

theorem room_lt : room n < 1 / 2 := by unfold room; linarith only [n.pos]

theorem span_eq : (1 - n.p) * (1 - 2 * agreementFlip n.p) = span n := by
  unfold span
  linarith only [half_flip n]

def netFlip (u : ℝ) := TwoState.crossover (agreementFlip n.p) u

theorem cross_eq (u : ℝ) :
    (1 - n.p) * netFlip n u = n.p / 2 + span n * u := by
  rw [netFlip,TwoState.crossover,mul_add,← mul_assoc,half_flip,span_eq]

theorem cross_cap (u : ℝ) :
    2 * (1 - n.p) * (1 - netFlip n u) = 1 + 2 * (room n - span n * u) := by
  unfold room
  linarith only [cross_eq n u]

abbrev noisy := (symmetric u hu).comp (bitChannel n)
abbrev missing := (erase v hv).comp (bitChannel n)

theorem noisy_available : Available n (noisy n hu) := available n _
theorem missing_available : Available n (missing n hv) := available n _

theorem noisy_diagonal : diagonal (noisy n hu) = flipped (flip_range n) hu :=
  diagonal_readout n _

theorem missing_diagonal : diagonal (missing n hv) = erased (flip_range n) hv :=
  diagonal_readout n _

/-- Full gain at the actual prior. -/
def advantage (u v : ℝ) := span n * u * (1 - 2 * v)

include hu hv in
theorem advantage_nonneg : 0 ≤ advantage n u v :=
  mul_nonneg (mul_nonneg (span_pos n).le hu.1) (by linarith only [hv.2])

theorem scaled_peak (u v : ℝ) :
    (1 - n.p) * TwoState.peak (agreementFlip n.p) u v = advantage n u v := by
  rw [TwoState.peak,TwoState.crossover,add_sub_cancel_left,advantage,← span_eq]
  ring

theorem uniform_flip :
    (noisy n hu).deficiency (missing n hv) = TwoState.peak (agreementFlip n.p) u v := by
  rw [uniform_diagonal n (noisy_available n hu) (missing_available n hv),
    noisy_diagonal,missing_diagonal,uniform_peak]

theorem ternary :
    advantage n u v ∈ values n (Option Bool) (noisy n hu) (missing n hv) := by
  let m := 1 - n.p
  let w (i) := m * fairWeights i
  let d := decline (netFlip n u)
  have h : w ∈ band n := by
    change (m * (1 / 2) ∈ Icc (1 / 2 - n.p) (1 / 2 : ℝ)) ∧ m * (1 / 2) + m * (1 / 2) = m
    unfold m
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [n.pos]
  let g := fun i j => m * d i j
  have e (i j) : g i j = 0 + m * d i j := (zero_add _).symm
  have b (i j) : g i j ∈ Icc 0 (w i) := by
    obtain ⟨x,y⟩ := decline_bound (crossover_mem (flip_range n) hu) i j
    exact ⟨mul_nonneg (mass_pos n).le x,mul_le_mul_of_nonneg_left y (mass_pos n).le⟩
  refine (values_iff n (noisy_available n hu) (missing_available n hv) _ _).mpr
    ⟨g,⟨w,h,b⟩,?_⟩
  rw [noisy_diagonal,missing_diagonal,row_affine _ (fun _ => 0) (mass_pos n).le e,
    row_affine _ (fun _ => 0) (mass_pos n).le e,add_sub_add_left_eq_sub,← mul_sub]
  exact ((congrArg ((1 - n.p) * ·) (decline_peak (flip_range n) hu hv)).trans
    (scaled_peak n u v)).symm

theorem full :
    IsGreatest ((noisy n hu).gains (missing n hv) (prior n).prob) (advantage n u v) := by
  refine ⟨subset n _ (ternary n hu hv),?_⟩
  simpa only [uniform_flip,scaled_peak] using
    upper n (noisy_available n hu) (missing_available n hv)

end Rati.Condensation.NoisyParity.Words.Public
