/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-!
# Reducing a positive finite support

Preserve k moments, including total mass, and do not increase one
additional linear cost. A support of size at most k suffices.
-/

namespace Rati.Condensation

section
variable {I K : Type} [Fintype I] [Fintype K] (f : I → K → ℝ) (c : I → ℝ)

private theorem direction (large : Fintype.card K < Fintype.card I) :
    ∃ d : I → ℝ, (∀ k, ∑ i, d i * f i k = 0) ∧ (∑ i, d i * c i) ≤ 0 ∧ ∃ i, d i ≠ 0 := by
  have dependent : ¬ LinearIndependent ℝ f := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at le
    exact large.not_ge le
  obtain ⟨d,eq,i,ne⟩ := Fintype.not_linearIndependent_iff.mp dependent
  have zero (k : K) : ∑ j, d j * f j k = 0 := by
    simpa [Finset.sum_apply] using congrFun eq k
  rcases le_total (∑ j, d j * c j) 0 with h | h
  · exact ⟨d,zero,h,i,ne⟩
  · exact ⟨fun j => -d j, fun k => by simp [Finset.sum_neg_distrib, zero],
      by simpa [Finset.sum_neg_distrib] using h, i, neg_ne_zero.mpr ne⟩

private theorem remove_atom (k : K) (one : ∀ i, f i k = 1)
    (w : I → ℝ) (pos : ∀ i, 0 < w i) (large : Fintype.card K < Fintype.card I) :
    ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ (∃ i, v i = 0) ∧
      (∀ a, ∑ i, v i * f i a = ∑ i, w i * f i a) ∧ (∑ i, v i * c i) ≤ ∑ i, w i * c i := by
  obtain ⟨d,zero,sign,i,ne⟩ := direction f c large
  have total : ∑ j, d j = 0 := by simpa [one] using zero k
  have neg : ∃ j, d j < 0 := by
    by_contra! no
    exact ne ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => no j)).mp total i (Finset.mem_univ _))
  let A := Finset.univ.filter (fun j => d j < 0)
  have some : A.Nonempty := by simpa [A, Finset.Nonempty] using neg
  obtain ⟨j,hj,best⟩ := A.exists_min_image (fun l => w l / -d l) some
  have down := (Finset.mem_filter.mp hj).2
  let t := w j / -d j
  have ht : 0 < t := div_pos (pos j) (neg_pos.mpr down)
  let v := fun l => w l + t * d l
  have price (g : I → ℝ) :
      ∑ l, v l * g l = ∑ l, w l * g l + t * ∑ l, d l * g l := by
    simp only [v, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨v, ?_, ⟨j, ?_⟩, fun a => ?_, ?_⟩
  · intro l
    rcases lt_or_ge (d l) 0 with h | h
    · have bound : t ≤ w l / -d l :=
        best l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      unfold v
      linarith only [(le_div_iff₀ (neg_pos.mpr h)).mp bound]
    · exact add_nonneg (pos l).le (mul_nonneg ht.le h)
  · unfold v
    have eq : t * -d j = w j := div_mul_cancel₀ _ (neg_pos.mpr down).ne'
    linarith
  · rw [price (fun i => f i a), zero, mul_zero, add_zero]
  · rw [price]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le sign)

end

/-- Preserve finitely many moments, including the constant one, with
at most that many atoms and no increase in the cost c. -/
public theorem sparsify {I K : Type} [Fintype I] [Fintype K] (f : I → K → ℝ) (c : I → ℝ)
    (k : K) (one : ∀ i, f i k = 1) (w : I → ℝ) (pos : ∀ i, 0 < w i) :
    ∃ (J : Type) (_ : Fintype J) (e : J → I) (u : J → ℝ), Fintype.card J ≤ Fintype.card K ∧
      (∀ j, 0 < u j) ∧ (∀ a, ∑ j, u j * f (e j) a = ∑ i, w i * f i a) ∧
      (∑ j, u j * c (e j)) ≤ ∑ i, w i * c i := by
  classical
  rcases le_or_gt (Fintype.card I) (Fintype.card K) with le | large
  · exact ⟨I, inferInstance, id, w, le, pos, fun _ => rfl, le_rfl⟩
  obtain ⟨v,nonneg,⟨i,hi⟩,moments,cost⟩ := remove_atom f c k one w pos large
  let S := {j // 0 < v j}
  have lt : Fintype.card S < Fintype.card I :=
    Fintype.card_subtype_lt (x := i) (by simp [hi])
  have restrict (g : I → ℝ) : ∑ j : S, v j * g j = ∑ i, v i * g i := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j => 0 < v j)) (fun j => by simp)
      (fun j => v j * g j), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases (nonneg j).eq_or_lt with h | h
    · simp [← h]
    · simp [h]
  obtain ⟨J,inst,e,u,size,hu,m,le⟩ := sparsify (fun j : S => f j) (fun j : S => c j)
    k (fun j => one j) (fun j : S => v j) (fun j => j.2)
  exact ⟨J,inst,fun j => (e j).1,u,size,hu,
    fun a => (m a).trans ((restrict (fun j => f j a)).trans (moments a)),
    le.trans ((restrict c).trans_le cost)⟩
termination_by Fintype.card I

end Rati.Condensation
