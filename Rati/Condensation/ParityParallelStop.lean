/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelAtom

/-!
# The upper endpoint is a single rare-atom equation
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V} {q : ℝ}

theorem noise_sum (h : q ∈ Icc (0 : ℝ) 1) (up : n.p < m.p) :
    binEntropy n.p + side n.p q < binEntropy m.p + side m.p q :=
  add_lt_add_of_lt_of_le (flip_lt up) (side_mono up.le h)

theorem unique_stop (h : q ∈ Ioc (0 : ℝ) 1) :
    ∃! n : Noise, binEntropy n.p + side n.p q = log 2 := by
  let f (p : ℝ) := binEntropy p + side p q
  have c : Continuous f := by unfold f side; fun_prop
  have a : f 0 < log 2 := by
    simp only [f,side,binEntropy_zero,zero_mul,zero_add,sub_zero,one_mul]
    linarith only [binEntropy_le_log_two (p := q),log_pos (by norm_num : (1 : ℝ) < 2)]
  have b : log 2 < f (1/2) := by
    have t : 0 < binEntropy (1/2*q) :=
      binEntropy_pos (by linarith only [h.1]) (by linarith only [h.2])
    have e : binEntropy (1/2) = log 2 := by rw [one_div,binEntropy_two_inv]
    simp only [f,side,show (1:ℝ)-1/2 = 1/2 by norm_num,e]
    linarith only [t]
  obtain ⟨p,hp,k⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1/2)
    c.continuousOn (show log 2 ∈ Ioo _ _ from ⟨a,b⟩)
  let z : Noise := ⟨p,hp.1,hp.2⟩
  refine ⟨z,k,fun m e => ?_⟩
  have eq : binEntropy m.p + side m.p q = binEntropy z.p + side z.p q := e.trans k.symm
  rcases lt_trichotomy m.p z.p with l|t|r
  · exact ((noise_sum (Ioc_subset_Icc_self h) l).ne eq).elim
  · have same {a b : Noise} (e : a.p = b.p) : a = b := by cases a; cases b; cases e; rfl
    exact same t
  exact ((noise_sum (Ioc_subset_Icc_self h) r).ne eq.symm).elim

/-- The unique noise where the price of marking a smallest atom
matches the cost of silence. -/
def stop (μ : Law U) (ν : Law V) : Noise :=
  (unique_stop (least_range μ ν)).exists.choose

theorem stop_eq (μ : Law U) (ν : Law V) :
    binEntropy (stop μ ν).p + side (stop μ ν).p (leastAtom μ ν) = log 2 :=
  (unique_stop (least_range μ ν)).exists.choose_spec

theorem before_stop :
    n.p < (stop μ ν).p ↔ side n.p (leastAtom μ ν) < log 2 - binEntropy n.p := by
  have eq := stop_eq μ ν
  have a := Ioc_subset_Icc_self (least_range μ ν)
  constructor
  · intro h
    linarith only [noise_sum a h,eq]
  intro h
  apply lt_of_not_ge
  intro le
  linarith only [h,eq,flip_le le,side_mono le a]

end Rati.Condensation.NoisyParity.Masks.Parallel
