/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDiagonalBias
import Rati.Condensation.ParityOnset

/-!
# Bounding the onset of savings with a common binary law
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

/-- The unrestricted optimum with two copies of one binary law can
always use the best local tests, or keep the old solution. -/
theorem common_le_diagonal (n : Noise) : commonValue Bool n.p ≤ Diagonal.value n := by
  rcases (Diagonal.le_target n).eq_or_lt with eq|lt
  · exact (common_bounds n Bool).2.trans_eq eq.symm
  obtain ⟨μ,e⟩ := Diagonal.realize n lt
  exact (common_le Bool le_rfl (law n μ μ).push_id (raw_decodes obs (priority id id))).trans_eq e

theorem common_lt_of_diagonal {n : Noise} (high : Diagonal.crossing.p < n.p) :
    commonValue Bool n.p < n.target :=
  (common_le_diagonal n).trans_lt ((Diagonal.value_lt_iff n).mpr ((Diagonal.sign n).mpr high))

/-- The open set of noise levels where some common binary law helps.
The shared record may use arbitrary extra randomness. -/
def binaryWins : Set ℝ :=
  Ioo 0 (1/2) ∩ {p | commonValue Bool p < min (binEntropy p / 2) (log 2 - binEntropy p)}

theorem mem_binaryWins {n : Noise} : n.p ∈ binaryWins ↔ commonValue Bool n.p < n.target :=
  ⟨fun h => h.2,fun h => ⟨⟨n.pos,n.small⟩,h⟩⟩

theorem isOpen_binaryWins : IsOpen binaryWins :=
  isOpen_Ioo.inter (isOpen_lt (continuous_commonValue Bool)
    (show Continuous fun p => min (binEntropy p / 2) (log 2 - binEntropy p) by fun_prop))

theorem diagonal_tail : Ioo Diagonal.crossing.p (1/2) ⊆ binaryWins := by
  intro p hp
  let n : Noise := ⟨p,Diagonal.crossing.pos.trans hp.1,hp.2⟩
  exact (mem_binaryWins (n := n)).mpr (common_lt_of_diagonal hp.1)

theorem binaryWins_nonempty : binaryWins.Nonempty :=
  (nonempty_Ioo.mpr Diagonal.crossing.small).mono diagonal_tail

/-- First possible improvement using two independent copies of the
same binary law, allowing the bias to vary with the noise. -/
def binaryOnset : ℝ := sInf binaryWins

theorem binaryOnset_bounds : binaryOnset ∈ Ioc star.p Diagonal.crossing.p := by
  obtain ⟨ε,pos,no⟩ := binary_plateau
  have lower : star.p + ε ∈ lowerBounds binaryWins := by
    intro p hp
    let n : Noise := ⟨p,hp.1.1,hp.1.2⟩
    exact le_of_not_gt fun h => ((mem_binaryWins (n := n)).mp hp).ne (no n h)
  refine ⟨(lt_add_of_pos_right star.p pos).trans_le (le_csInf binaryWins_nonempty lower),?_⟩
  by_contra! h
  obtain ⟨p,lo,up⟩ := exists_between (lt_min h Diagonal.crossing.small)
  exact (lt_min_iff.mp up).1.not_ge (csInf_le ⟨_,lower⟩
    (diagonal_tail ⟨lo,(lt_min_iff.mp up).2⟩))

theorem binaryOnset_lt {p : ℝ} (hp : p ∈ binaryWins) : binaryOnset < p := by
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp isOpen_binaryWins p hp
  have mem : p - ε/2 ∈ binaryWins := by
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have bdd : BddBelow binaryWins := ⟨0,fun _ h => h.1.1.le⟩
  exact (csInf_le bdd mem).trans_lt (by linarith)

theorem binary_no_saving {n : Noise} (lo : n.p ≤ binaryOnset) :
    commonValue Bool n.p = n.target :=
  ((common_bounds n Bool).2).eq_or_lt.resolve_right fun h =>
    lo.not_gt (binaryOnset_lt (mem_binaryWins.mpr h))

theorem before_binary_win {p : ℝ} (high : binaryOnset < p) :
    ∃ n : Noise, n.p < p ∧ commonValue Bool n.p < n.target := by
  obtain ⟨q,hq,lt⟩ := exists_lt_of_csInf_lt binaryWins_nonempty high
  exact ⟨⟨q,hq.1.1,hq.1.2⟩,lt,hq.2⟩

end Rati.Condensation.NoisyParity.Masks
