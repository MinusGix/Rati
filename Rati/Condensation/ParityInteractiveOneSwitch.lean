/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneRoot
import Rati.Condensation.ParityTrialCosts

/-!
# Where a single mark first competes with a full bit
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

open Rati.Condensation.Bracket

variable {n m : Noise}

theorem continuous_mark {P : Type} [TopologicalSpace P] (f : P → Noise)
    (hf : Continuous fun x => (f x).p) : Continuous fun x => mark (f x) := by
  let g : P → Icc (0 : ℝ) 1 := fun x => ⟨mark (f x),Ioo_subset_Icc_self (mark_mem _)⟩
  have graph : Function.graph g =
      {w : P × Icc (0 : ℝ) 1 | binEntropy (w.2/2) = log 2 - binEntropy (f w.1).p} := by
    ext ⟨x,y⟩
    rw [Function.mem_graph,mem_ofPred_eq,Subtype.ext_iff]
    exact eq_comm.trans (mark_iff _ y.2)
  have c : Continuous g := by
    rw [continuous_iff_isClosed_graph,graph]
    exact isClosed_eq (by fun_prop) (continuous_const.sub
      (binEntropy_continuous.comp (hf.comp continuous_fst)))
  exact c.subtype_val

theorem mark_strict (up : n.p < m.p) : mark m < mark n :=
  mul_lt_mul_of_pos_left (dual_anti n up) (by norm_num)

def lowP : ℚ := 0.098139351474485722
def highP : ℚ := 0.098139351474485725

private def lo : Noise := ⟨lowP,by norm_num [lowP],by norm_num [lowP]⟩
private def hi : Noise := ⟨highP,by norm_num [highP],by norm_num [highP]⟩
private def probe : ℚ := 0.245299919213264

theorem mark_compare (n : Noise) {q : ℝ} (h : q ∈ Icc (0 : ℝ) 1) :
    (q < mark n ↔ binEntropy (q/2) + binEntropy n.p < log 2) ∧
    (mark n < q ↔ log 2 < binEntropy (q/2) + binEntropy n.p) := by
  have i : q/2 ∈ Icc (0 : ℝ) (2⁻¹) := by constructor <;> linarith only [h.1,h.2]
  have j : (dual n).p ∈ Icc (0 : ℝ) (2⁻¹) :=
    ⟨(dual n).pos.le,by linarith only [(dual n).small]⟩
  have k := binEntropy_strictMonoOn.lt_iff_lt i j
  have l := binEntropy_strictMonoOn.lt_iff_lt j i
  rw [dual_eq,Weak.information] at k l
  unfold mark
  constructor
  · rw [← lt_sub_iff_add_lt,k]
    constructor <;> intro e <;> linarith only [e]
  rw [← sub_lt_iff_lt_add,l]
  constructor <;> intro e <;> linarith only [e]

private theorem sample :
    (probe : ℝ) < mark lo ∧ mark hi < (probe : ℝ) ∧ mark lo < 1/4 ∧
    binEntropy lo.p < side lo.p probe ∧ side hi.p probe < binEntropy hi.p := by
  have a : (probe : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num [probe]
  have b : probe ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have l : lo.p = lowP := rfl
  have u : hi.p = highP := rfl
  have x := binary_spec (Trial.noise_mem l)
  have y := binary_spec (Trial.noise_mem u)
  have z := binary_spec (show probe/2 ∈ Ioo (0 : ℚ) 1 by decide +kernel)
  have k := binary_spec (show (1/8:ℚ) ∈ Ioo (0 : ℚ) 1 by decide +kernel)
  have i := (Trial.cost_estimates l b b).2.1
  have j := (Trial.cost_estimates u b b).2.1
  refine ⟨(mark_compare lo a).1.mpr ?_,(mark_compare hi a).2.mpr ?_,
    (mark_compare lo (by norm_num)).2.mpr ?_,x.lt i (by decide +kernel),
    j.lt y (by decide +kernel)⟩
  · rw [l]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (z.add x).lt Trial.two (by decide +kernel)
  · rw [u]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using Trial.two.lt (z.add y) (by decide +kernel)
  have e := Trial.two.lt (k.add x) (by decide +kernel)
  change log 2 < binEntropy (1/4/2) + binEntropy (lowP : ℝ)
  norm_num at e ⊢
  exact e

theorem root_exists :
    ∃ n : Noise, n.p ∈ Ioo (lowP : ℝ) highP ∧ side n.p (mark n) = binEntropy n.p := by
  obtain ⟨a,b,c,d,e⟩ := sample
  have u : (probe : ℝ) ∈ Icc (0 : ℝ) (1/2) := by norm_num [probe]
  have l : 0 < side lo.p (mark lo) - binEntropy lo.p :=
    sub_pos.mpr (d.trans (side_rises lo u
      ⟨(mark_mem lo).1.le,by linarith only [c]⟩ a))
  have r : side hi.p (mark hi) - binEntropy hi.p < 0 :=
    sub_neg.mpr ((side_rises hi ⟨(mark_mem hi).1.le,b.le.trans u.2⟩ u b).trans e)
  have t : lo.p < hi.p := Rat.cast_lt.mpr (by decide +kernel : lowP < highP)
  let P := Icc lo.p hi.p
  let f : P → Noise := fun x => ⟨x,lo.pos.trans_le x.2.1,x.2.2.trans_lt hi.small⟩
  let L : P := ⟨lo.p,left_mem_Icc.mpr t.le⟩
  let R : P := ⟨hi.p,right_mem_Icc.mpr t.le⟩
  let g (x : P) := side (f x).p (mark (f x)) - binEntropy (f x).p
  have c : Continuous g := by
    have a : Continuous fun x => (f x).p := continuous_subtype_val
    have b := continuous_mark f a
    unfold g side
    fun_prop
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨x,_,e⟩ := isPreconnected_univ.intermediate_value
    (mem_univ R) (mem_univ L) c.continuousOn (show (0:ℝ) ∈ Icc (g R) (g L) from ⟨r.le,l.le⟩)
  have a : L ≠ x := fun h => l.ne ((congrArg g h).trans e).symm
  have b : x ≠ R := fun h => r.ne ((congrArg g h.symm).trans e)
  exact ⟨f x,⟨lt_of_le_of_ne x.2.1 (fun h => a (Subtype.ext h)),
    lt_of_le_of_ne x.2.2 (fun h => b (Subtype.ext h))⟩,sub_eq_zero.mp e⟩

def switchNoise := root_exists.choose

theorem bracket : switchNoise.p ∈ Ioo (lowP : ℝ) highP := root_exists.choose_spec.1

theorem switch_eq : side switchNoise.p (mark switchNoise) = binEntropy switchNoise.p :=
  root_exists.choose_spec.2

theorem mark_cap : mark switchNoise < 1 / 4 :=
  (mark_strict (n := lo) bracket.1).trans sample.2.2.1

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
