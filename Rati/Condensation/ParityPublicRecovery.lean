/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicRisk
import Rati.Learning.TwoStateRecovery

/-!
# One prediction test for retaining the most useful public observation

The Bayesian shortfall for either reader's bit measures the fair
testing risk of the readout. This controls uniform deficiency
against the full public bit, with both endpoints sharp.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning
open Channel TwoState Rati.Math

variable (n : Noise) {Y : Type} [Fintype Y]

/-- Bayes error for one original parity, above the full bit's error p. -/
def shortfall (i : Bool) (K : Channel (Bool × Bool) Y ℝ) :=
  1 - n.p - K.bayesValue (prior n) (predict i)

theorem shortfall_eq (i : Bool) (G : Channel Bool Y ℝ) :
    shortfall n i (G.comp (bitChannel n)) = risk G (span n) (span n / 2) := by
  have l : (1 - n.p) * (1 / 2 - agreementFlip n.p) = span n / 2 := by
    unfold span
    linarith only [half_flip n]
  rw [shortfall,bit_pick,← comp_assoc,prediction,common,curve_input,
    show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num,← gain_scale _ _ _ _ (mass_pos n).le,l,
    risk_eq,show span n - span n / 2 = span n / 2 by ring]
  unfold span
  ring

@[simp]
theorem shortfall_bit (i : Bool) : shortfall n i (bitChannel n) = 0 := by
  simpa only [id_comp,risk_id (show span n / 2 ∈ Icc 0 (span n) by
    constructor <;> linarith only [span_pos n])] using shortfall_eq n i Channel.id

theorem bit_available : Available n (bitChannel n) := by
  simpa only [id_comp] using available n Channel.id

theorem recovery_eq (G : Channel Bool Y ℝ) :
    (1 - n.p) * (G.comp (bitChannel n)).deficiency (bitChannel n) =
      span n * G.deficiency Channel.id := by
  have h := uniform n G Channel.id
  rw [id_comp] at h
  rw [h,← mul_assoc,span_eq]

/-- Sharp upper bound on the uniform deficiency scaled by the agreement mass. -/
def ceiling (g : ℝ) := Tent.meeting (span n) g

theorem ceiling_bound {g : ℝ} (p : 0 ≤ g) : ceiling n g ≤ 2 * g :=
  Tent.meeting_le (span_pos n) p

variable [Nonempty Y] {K : Channel (Bool × Bool) Y ℝ} (k : Available n K)
include k

theorem shortfall_range (i : Bool) : shortfall n i K ∈ Icc 0 (span n / 2) := by
  obtain ⟨G,rfl⟩ := (attainable_iff_bit n _).mp k
  rw [shortfall_eq]
  exact (risk_profile G _).middle (span_pos n)

theorem shortfall_agree (i j : Bool) : shortfall n i K = shortfall n j K := by
  obtain ⟨G,rfl⟩ := (attainable_iff_bit n _).mp k
  rw [shortfall_eq,shortfall_eq]

/-- Every task under every prior. The scale 1-p converts the
uniform deficiency to the total mass of the agreement rows. -/
theorem transfer (i : Bool) :
    (1 - n.p) * K.deficiency (bitChannel n) ∈
      Icc (shortfall n i K) (ceiling n (shortfall n i K)) := by
  obtain ⟨G,rfl⟩ := (attainable_iff_bit n _).mp k
  rw [shortfall_eq,recovery_eq]
  exact TwoState.recovery G (span_pos n)

theorem recovers_iff (i : Bool) :
    K.BlackwellDominates (bitChannel n) ↔ shortfall n i K = 0 := by
  rw [← deficiency_zero]
  have t := transfer n k i
  have a := (shortfall_range n k i).1
  constructor
  · intro e
    exact (t.1.trans_eq (by rw [e,mul_zero])).antisymm a
  intro e
  have b := t.2.trans (ceiling_bound n a)
  apply le_antisymm _ deficiency_nonneg
  apply le_of_mul_le_mul_left _ (mass_pos n)
  linarith only [e,b]

omit k [Nonempty Y] in
theorem transfer_endpoints {g : ℝ} (h : g ∈ Icc 0 (span n / 2)) :
    ∃ K L : Channel (Bool × Bool) Bool ℝ,
      Available n K ∧ Available n L ∧
      (∀ i, shortfall n i K = g ∧ shortfall n i L = g) ∧
      (1 - n.p) * K.deficiency (bitChannel n) = g ∧
      (1 - n.p) * L.deficiency (bitChannel n) = ceiling n g := by
  have p := span_pos n
  refine ⟨_,_,available n (symmetric _ (single_rate p h)),
    available n (oneSided _ (double_rate p h)),fun i => ?_,?_,?_⟩
  · rw [shortfall_eq,shortfall_eq,symmetric_middle p h,oneSided_middle p h]
    exact ⟨rfl,rfl⟩
  · rw [recovery_eq,symmetric_recovery p h]
  rw [recovery_eq,oneSided_recovery p h,ceiling]

end Rati.Condensation.NoisyParity.Words.Public
