/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Precompose
import Rati.Learning.TwoStateComparison

/-!
# Uniform comparison through a common bit

Only two original states are needed when the prior can be
chosen freely. All other input rows are mixtures of those
two for both observations, with exactly the same weights.
-/

noncomputable section
namespace Rati.Learning.Channel.Intermediate
open Set Rati.Math

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (C : Channel X Bool ℝ) (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ)

/-- A pair of states bracketing all chances of the intermediate bit. -/
def Extremes (s : Bool → X) :=
  ∀ x, C x true ∈ Icc (C (s false) true) (C (s true) true)

omit [Fintype X] in
theorem extremes [Finite X] [Nonempty X] : ∃ s, Extremes C s := by
  let := Fintype.ofFinite X
  obtain ⟨i,l⟩ := finMin_exists (fun x => C x true)
  obtain ⟨j,h⟩ := finMax_exists (fun x => C x true)
  exact ⟨fun b => if b then j else i,fun x =>
    ⟨l.symm.trans_le (finMin_le _ x),(le_finMax _ x).trans_eq h⟩⟩

/-- Restriction to two rows, allowing them to coincide. -/
def ends (s : Bool → X) : Channel Bool Bool ℝ := ⟨fun i => C (s i)⟩

omit [Fintype X] in
theorem through_ends {s : Bool → X} (h : Extremes C s) :
    ∃ T : Channel X Bool ℝ, (ends C s).comp T = C := by
  have g (x) : C x true ∈ segment ℝ (C (s false) true) (C (s true) true) := by
    rw [segment_eq_Icc ((h x).1.trans (h x).2)]
    exact h x
  choose a b p q u v using g
  let T : Channel X Bool ℝ :=
    ⟨fun x => ⟨fun i => if i then b x else a x,
      by rintro (_|_) <;> [exact p x; exact q x],
      by rw [Fintype.sum_bool,add_comm]; exact u x⟩⟩
  refine ⟨T,?_⟩
  ext x z
  have e : (ends C s).comp T x true = C x true := by
    rw [comp_apply,Fintype.sum_bool,add_comm]
    exact v x
  cases z
  · have l := ((ends C s).comp T x).sum_eq_one
    have r := (C x).sum_eq_one
    rw [Fintype.sum_bool,e] at l
    rw [Fintype.sum_bool] at r
    exact add_left_cancel (l.trans r.symm)
  exact e

variable [Nonempty X] [Nonempty Z] {s : Bool → X}

theorem deficiency_ends (h : Extremes C s) :
    (K.comp C).deficiency (L.comp C) =
      (K.comp (ends C s)).deficiency (L.comp (ends C s)) := by
  classical
  obtain ⟨T,g⟩ := through_ends C h
  have f : C.comp (Channel.ofDet s) = ends C s := by
    ext x z
    simp [ends,ite_mul]
  apply le_antisymm
  · simpa only [comp_assoc,g] using
      deficiency_precomp T (K.comp (ends C s)) (L.comp (ends C s))
  simpa only [comp_assoc,f] using deficiency_precomp (Channel.ofDet s) (K.comp C) (L.comp C)

open TwoState

/-- At most one ordinary guess per reference output, always
between the same two extreme original states. -/
theorem uniform [Nonempty Y] (h : Extremes C s) :
    (K.comp C).deficiency (L.comp C) =
      max 0 (finMax fun y => gap (K.comp (ends C s)) (L.comp (ends C s))
        (cut (K.comp (ends C s)) y)) := by
  rw [deficiency_ends C K L h,TwoState.exact]

end Rati.Learning.Channel.Intermediate
