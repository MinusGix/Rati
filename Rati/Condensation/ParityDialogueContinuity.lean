/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueGap

/-!
# Continuity of the two rates in the switch test
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable {P : Type} [TopologicalSpace P] (f : P → Noise) (hf : Continuous fun x => (f x).p)
include hf

theorem continuous_fullRate : Continuous (fun x => fullRate (f x)) := by
  let g : P → Icc (0 : ℝ) 1 := fun x => ⟨_,Ioo_subset_Icc_self (full_unit (f x))⟩
  have graph : Function.graph g =
      {w : P × Icc (0 : ℝ) 1 | side (f w.1).p w.2 = Priority.left (f w.1).p w.2 1} := by
    ext ⟨x,y⟩
    rw [Function.mem_graph,mem_ofPred_eq]
    constructor
    · rintro rfl
      exact full_eq _
    intro e
    exact Subtype.ext (full_unique _ y.2 e).symm
  have c : Continuous g := by
    rw [continuous_iff_isClosed_graph,graph]
    have hc := hf.comp (continuous_fst (Y := Icc (0 : ℝ) 1))
    exact isClosed_eq (by unfold side; fun_prop) (by unfold Priority.left; fun_prop)
  exact c.subtype_val

theorem continuous_fullPrice : Continuous (fun x => fullPrice (f x)) := by
  have k := continuous_fullRate f hf
  unfold fullPrice side
  fun_prop

theorem continuous_short (p : ∀ x, (f x).p ≤ 1 / 10) :
    Continuous (fun x => short (f x)) := by
  let K := Icc (0 : ℝ) (1/2)
  let g : P → K := fun x => ⟨_,Ioo_subset_Icc_self (short_small _ (p x))⟩
  have graph : Function.graph g =
      {w : P × K | Priority.left (f w.1).p (fullRate (f w.1)) w.2 = fullPrice (f w.1)} := by
    ext ⟨x,y⟩
    rw [Function.mem_graph,mem_ofPred_eq]
    constructor
    · rintro rfl
      exact short_eq _
    intro e
    exact Subtype.ext (short_unique (f x) ⟨y.2.1,y.2.2.trans_lt (by norm_num)⟩ e).symm
  have c : Continuous g := by
    rw [continuous_iff_isClosed_graph,graph]
    have hc := hf.comp (continuous_fst (Y := K))
    have u := (continuous_fullRate f hf).comp (continuous_fst (Y := K))
    exact isClosed_eq (by unfold Priority.left; fun_prop)
      ((continuous_fullPrice f hf).comp continuous_fst)
  exact c.subtype_val

theorem continuous_gap (p : ∀ x, (f x).p ≤ 1 / 10) :
    Continuous (fun x => gap (f x)) := by
  have a := continuous_fullRate f hf
  have b := continuous_short f hf p
  have c := continuous_fullPrice f hf
  unfold gap joint Priority.left side entropy second
  fun_prop

end Rati.Condensation.NoisyParity.Masks.Dialogue
