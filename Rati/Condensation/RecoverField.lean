/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RepeatableParts

/-!
# Recover the ring and field from the repeatable probabilities

The nonconstant events determine the additive positive cone,
the intersection with the source ring and its full fraction field.
The only exception is when there are no such events.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set TwoReader.Experiment
variable {E : Type} [Fintype E] {σ : Law E} {x : ℝ}

theorem split_sums_iff (a : (splitValues σ).Nonempty) :
    x ∈ AddSubmonoid.closure (splitValues σ) ↔
      x = 0 ∨ x ∈ sourceField σ ∧ Positive σ x := by
  constructor
  · intro u
    induction u using AddSubmonoid.closure_induction with
    | mem x h =>
      exact .inr ⟨h.2.field,((recurring_iff h.1).mp h.2).2.2.1⟩
    | zero => exact .inl rfl
    | add x y _ _ h k =>
      rcases h with rfl|⟨p,q⟩
      · simpa only [zero_add] using k
      rcases k with rfl|⟨i,j⟩
      · exact .inr (by simpa using And.intro p q)
      exact .inr ⟨add_mem p i,q.add j⟩
  rintro (rfl|⟨p,q⟩)
  · exact zero_mem _
  exact sum_of_positive a ⟨x,p⟩ q

theorem split_ring (a : (splitValues σ).Nonempty) :
    Subring.closure (splitValues σ) = sourceRing σ ⊓ (sourceField σ).toSubring := by
  refine le_antisymm ?_ ?_
  · exact Subring.closure_le.mpr (fun _ h => ⟨h.2.mem,h.2.field⟩)
  rintro x ⟨m,v⟩
  let y : sourceField σ := ⟨x,v⟩
  obtain ⟨c,w⟩ := ((places_finite σ).image (fun ι => -ι y)).bddAbove
  obtain ⟨n,l⟩ := exists_nat_gt c
  have b : Positive σ (x+n) := by
    apply (positive_iff_places (show x + n ∈ sourceField σ from add_mem v (natCast_mem _ _))).mpr
    refine ⟨add_mem m (natCast_mem _ _),fun ι h => ?_⟩
    change 0 < ι (y + n)
    rw [map_add,map_natCast]
    have f : -ι y ≤ c := w (Set.mem_image_of_mem _ h)
    linarith
  have t : ∀ z ∈ AddSubmonoid.closure (splitValues σ), z ∈ Subring.closure (splitValues σ) := by
    intro z h
    induction h using AddSubmonoid.closure_induction with
    | mem z u => exact Subring.subset_closure u
    | zero => exact zero_mem _
    | add _ _ _ _ u v => exact add_mem u v
  have g := t (x+n) ((split_sums_iff a).mpr (.inr ⟨add_mem v (natCast_mem _ _),b⟩))
  simpa only [add_sub_cancel_right] using sub_mem g (natCast_mem _ n)

theorem split_field (a : (splitValues σ).Nonempty) :
    Subfield.closure (splitValues σ) = sourceField σ := by
  refine le_antisymm ?_ ?_
  · exact Subfield.closure_le.mpr (fun _ h => h.2.field)
  refine Subfield.closure_le.mpr fun x h => ?_
  apply Subfield.subring_closure_le (splitValues σ)
  rw [split_ring a]
  exact ⟨h.1,Subfield.subset_closure h⟩

end Rati.Condensation.Law.Marginal.Arithmetic
