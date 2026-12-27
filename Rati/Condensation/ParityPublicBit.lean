/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAttainable
import Rati.Learning.IntermediateExtremes
import Rati.Learning.TwoStateCrossover

/-!
# Comparing two attainable public observations

Pick one reader uniformly and flip that bit with the agreement
crossover. Every attainable observation is a readout of the
result. The agreement rows determine the uniform deficiency.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState

variable (n : Noise) {Y Z : Type} [Fintype Y] [Fintype Z]

/-- Choose one coordinate uniformly, keeping its value alone. -/
def pick : Channel (Bool × Bool) Bool ℝ :=
  ⟨fun w => ProbDist.mix (1 / 2) (by norm_num) (by norm_num)
    (ProbDist.dirac w.1) (ProbDist.dirac w.2)⟩

def diagonal (K : Channel (Bool × Bool) Y ℝ) : Channel Bool Y ℝ :=
  ⟨fun i => K (i,i)⟩

theorem picked (K : Channel Bool Y ℝ) (i j y) :
    K.comp pick (i,j) y = (K i y + K j y) / 2 := by
  cases i <;> cases j <;> simp [comp_apply,pick] <;> ring

@[simp]
theorem diagonal_pick (K : Channel Bool Y ℝ) : diagonal (K.comp pick) = K := by
  ext i y
  change K.comp pick (i,i) y = _
  rw [picked]
  ring

theorem flip_range : agreementFlip n.p ∈ Icc 0 (1 / 2 : ℝ) :=
  Ioo_subset_Icc_self (flip_mem ⟨n.pos,n.small⟩)

abbrev common := symmetric (agreementFlip n.p) (flip_range n)

theorem bit_pick : bitChannel n = (common n).comp pick := by
  ext ⟨i,j⟩ b
  rw [picked]
  cases i <;> cases j <;> cases b <;>
    simp [bit_true,bit_false,announce,common,symmetric] <;> ring

@[simp]
theorem diagonal_readout (K : Channel Bool Y ℝ) :
    diagonal (K.comp (bitChannel n)) = K.comp (common n) := by
  rw [bit_pick,← comp_assoc,diagonal_pick]

theorem uniform_pick [Nonempty Z] (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ) :
    (K.comp pick).deficiency (L.comp pick) = K.deficiency L := by
  let S : Channel Bool (Bool × Bool) ℝ := Channel.ofDet (fun i => (i,i))
  apply deficiency_section pick K L S
  ext i j
  cases i <;> cases j <;> simp [S,comp_apply,ite_mul,pick,Channel.id]

/-- Arbitrary postprocessings and arbitrary finite output alphabets.
Worst-case error shrinks by exactly this factor. -/
theorem uniform [Nonempty Z] (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ) :
    (K.comp (bitChannel n)).deficiency (L.comp (bitChannel n)) =
      (1 - 2 * agreementFlip n.p) * K.deficiency L := by
  rw [bit_pick,← comp_assoc,← comp_assoc,uniform_pick,deficiency_input]

/-- The budget in the public experiment theorem is implicit here. -/
abbrev Available (K : Channel (Bool × Bool) Y ℝ) :=
  Experiment.Attainable (square n) read K (binaryRate n.p)

theorem available [Nonempty Y] (K : Channel Bool Y ℝ) :
    Available n (K.comp (bitChannel n)) := (attainable_iff_bit n _).mpr ⟨K,rfl⟩

theorem restore [Nonempty Y] {K : Channel (Bool × Bool) Y ℝ} (a : Available n K) :
    (diagonal K).comp pick = K := by
  obtain ⟨G,rfl⟩ := (attainable_iff_bit n _).mp a
  rw [diagonal_readout,bit_pick,comp_assoc]

theorem uniform_diagonal [Nonempty Y] [Nonempty Z]
    {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ}
    (a : Available n K) (b : Available n L) :
    K.deficiency L = (diagonal K).deficiency (diagonal L) := by
  simpa only [restore n a,restore n b] using uniform_pick (diagonal K) (diagonal L)

end Rati.Condensation.NoisyParity.Words.Public
