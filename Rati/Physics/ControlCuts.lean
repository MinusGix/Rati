/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFull
public import Rati.Physics.ControlResets

/-!
# Binary and unrestricted independent replacement

Even when every subset of the components is an independent cut, infinitely
many locally attainable values need not be jointly attainable. Here we test
both properties on the same coordinates, and classify the maximum-time
splits using just the binary property.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {S O A I : Type} {P : Plant S O A} {V : I → Type}
  {view : (i : I) → S → V i}

namespace CutView

variable (v : P.CutView view)

include v in
theorem autonomous (i : I) : P.Autonomous (Setoid.ker (view i)) := by
  have same : Setoid.ker (view i) = sameOn view {i} := by
    apply Setoid.ext
    intro x y
    exact ⟨fun h j hj => (show j = i from hj).symm ▸ h, fun h => h i rfl⟩
  rw [same]
  exact (v.parallel {i}).left

include v in
theorem separates : Function.Injective (fun s a => P.coordinate a s) := by
  obtain ⟨e, same⟩ := v.matchFactors
  exact fun s t eq => v.faithful
    (funext fun i => (same i s t).mpr (congrFun eq (e i)))

include v in
theorem all_subsets : Function.Surjective P.support := by
  obtain ⟨e, eq, _⟩ := v.uniqueFactors
  intro B
  obtain ⟨d, onB⟩ := v.realizes (e ⁻¹' B)
  refine ⟨d, ?_⟩
  ext a
  obtain ⟨i, rfl⟩ := e.surjective a
  change (e i).val ≤ d ↔ _
  rw [v.le_iff (eq i) onB, Set.singleton_subset_iff]
  rfl

include v in
/-- Test any proposed full product on the actual displayed coordinates.
No other decomposition can avoid a failure to assemble on these axes. -/
theorem product_iff : P.HasProduct ↔ Combines view ∧ P.CombinesAt view 1 := by
  constructor
  · intro yes
    have h := P.hasProduct_iff_atomic.mp yes
    obtain ⟨e, matchUp⟩ := v.matchFactors
    constructor
    · intro f
      obtain ⟨s, ok⟩ := h.combine (f ∘ e.symm)
      refine ⟨s, fun i => (matchUp i _ _).mpr ?_⟩
      simpa using ok (e i)
    · intro f
      obtain ⟨p, ok⟩ := h.controls 1 (f ∘ e.symm)
      refine ⟨p, fun i => funext fun s => (matchUp i _ _).mpr ?_⟩
      simpa using congrFun (ok (e i)) s
  · rintro ⟨states, acts⟩
    exact ⟨I, V, view, v.faithful, v.varies, v.autonomous, states, acts.all v.autonomous,
      v.covers⟩

include v in
theorem product_iff_finiteCharacter [Nonempty S] [Nonempty A] :
    P.HasProduct ↔ FiniteCharacter (states view) ∧ FiniteCharacter (P.effects view 1) := by
  let _ : Nonempty (Plan O A 1) := ⟨Plan.finish (Classical.arbitrary A) []⟩
  rw [v.product_iff]
  exact ⟨fun h => ⟨h.1.finiteCharacter _, h.2.finiteCharacter _⟩, fun h =>
    ⟨combines_of_finiteCharacter _ h.1 (fun i => (v.parallel {i}).state),
      combines_of_finiteCharacter _ h.2 (fun i => (v.parallel {i}).merge 1)⟩⟩

include v in
/-- Binary recombination suffices for classifying all ordered two-factor
products of the effect monoid. There may be infinitely many sites. -/
theorem maxSplit_iff (reset : P.Resettable) (wait : P.Implements 1 id) (L R : Set P.Effect) :
    P.cost.MaxSplit L R ↔ ∃! B : Set I, P.fixing view Bᶜ = L ∧ P.fixing view B = R := by
  constructor
  · intro k
    let d : P.Center := ⟨reset.decompose wait k, v.common.compatible _⟩
    have first : d.split.first = L := reset.first wait k
    have second : d.split.flip.first = R := reset.second wait k
    obtain ⟨B, onB⟩ := v.covers d.split
    refine ⟨B, ⟨(onB.first_eq v.faithful).symm.trans first,
      (onB.second_eq v.faithful).symm.trans second⟩, fun D hD => ?_⟩
    obtain ⟨e, onD⟩ := v.realizes D
    have same : e = d := Subtype.ext (Decomposition.determined (reset.preparable wait)
      ((onD.first_eq v.faithful).trans (hD.1.trans first.symm))
      ((onD.second_eq v.faithful).trans (hD.2.trans second.symm)))
    exact Set.Subset.antisymm ((v.le_iff onD onB).mp same.le) ((v.le_iff onB onD).mp same.ge)
  · rintro ⟨B, ⟨rfl, rfl⟩, _⟩
    exact (v.parallel B).maxSplit v.faithful wait

end CutView

/-- A coordinate system classifying every valid binary split by subsets. -/
def HasCuts (P : Plant S O A) : Prop :=
  ∃ (I : Type) (V : I → Type) (view : (i : I) → S → V i), P.CutView view

theorem hasCuts_iff (P : Plant S O A) :
    P.HasCuts ↔ P.CommonCoordinates ∧
      Function.Injective (fun s a => P.coordinate a s) ∧ Function.Surjective P.support := by
  constructor
  · rintro ⟨_, _, _, v⟩
    exact ⟨v.common, v.separates, v.all_subsets⟩
  · rintro ⟨common, seen, full⟩
    refine ⟨P.Factor, _, P.coordinate, seen, P.factor_varies, fun B => ?_,
      fun d => ⟨_, P.on_support ⟨d, common.compatible d⟩⟩⟩
    obtain ⟨d, rfl⟩ := full B
    exact (P.on_support d).parallel seen

theorem HasProduct.cuts (h : P.HasProduct) : P.HasCuts := by
  obtain ⟨I, V, view, v⟩ := h
  exact ⟨I, V, view, v.cuts⟩


/-- An operation on a two-valued coordinate satisfying the rectangular
laws must select the same side for all pairs of inputs. -/
theorem Decomposition.binary (d : P.Decomposition) (bit : S → Bool)
    (respects : ∀ x y z w, bit x = bit z → bit y = bit w →
      bit (d.pick x y) = bit (d.pick z w)) :
    (∀ x y, bit (d.pick x y) = bit x) ∨ ∀ x y, bit (d.pick x y) = bit y := by
  have one (x y) : bit (d.pick x y) = bit x ∨ bit (d.pick x y) = bit y := by
    by_cases eq : bit x = bit y
    · exact .inr ((respects _ _ _ _ eq rfl).trans (congrArg bit (d.diag y)))
    · exact (by decide : ∀ a b c : Bool, b ≠ c → a = b ∨ a = c) _ _ _ eq
  by_contra! bad
  obtain ⟨⟨x, y, xy⟩, ⟨z, w, zw⟩⟩ := bad
  rcases one (d.pick z x) (d.pick w y) with h | h
  · have a := respects x _ x _ rfl h
    rw [d.rect, d.right_pick, d.right_pick, d.diag] at a
    exact xy a
  · have a := respects _ w _ w h rfl
    rw [d.rect, d.left_pick, d.left_pick, d.diag] at a
    exact zw a

/-- With faithful nonconstant bits, validity of all named cuts and
interchange already rule out every unlisted split. -/
theorem cutView_of_bits (P : Plant S O A) (bit : I → S → Bool)
    (faithful : Function.Injective (fun s i => bit i s))
    (varies : ∀ i, ∃ s t, bit i s ≠ bit i t)
    (parallel : ∀ B, P.Parallel (V := fun _ => Bool) bit B) (common : P.CommonCoordinates) :
    P.CutView (V := fun _ => Bool) bit := by
  refine ⟨faithful, varies, parallel, fun d => ?_⟩
  have side (i : I) : (∀ x y, bit i (d.pick x y) = bit i x) ∨
      ∀ x y, bit i (d.pick x y) = bit i y := by
    obtain ⟨e, onI, _⟩ :=
      (P.parallel_iff_decomposition (V := fun _ => Bool) faithful {i}).mp (parallel _)
    have eq (x y) : e.left x y ↔ bit i x = bit i y := by
      rw [onI.left_eq faithful]
      exact ⟨fun h => h _ rfl, fun h j hj => (show j = i from hj).symm ▸ h⟩
    apply d.binary
    intro x y z w a b
    rw [← eq, e.left_iff, common.compatible e d,
      (e.left_iff _ _).mp ((eq _ _).mpr a), (e.left_iff _ _).mp ((eq _ _).mpr b)]
  exact ⟨{i | ∀ x y, bit i (d.pick x y) = bit i x}, fun x y =>
    ⟨fun _ h => h x y, fun i h => ((side i).resolve_left h) x y⟩⟩

end Rati.Physics.Embedded.Plant
