/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSpectrum
import Mathlib.Data.Fintype.Powerset

/-!
# When can all the Stone coordinates be set simultaneously?

The spectrum separates states, and all finite assignments of states work.
On a nonempty plant arbitrary assignments work precisely when the center
is finite. This restriction concerns the whole Stone spectrum. Some infinite
plants also have other presentations as unrestricted Cartesian products.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A : Type} {P : Plant S O A}

namespace Center

/-- The basic clopen set picked out by a central split. -/
def region (d : P.Center) : Set P.Spectrum := {i | d ∉ i.ideal}

theorem region_injective : Function.Injective (region (P := P)) := by
  intro d e eq
  apply Center.ext
  intro x y
  apply P.germ_injective
  funext i
  have a : d ∉ i.ideal ↔ e ∉ i.ideal := Set.ext_iff.mp eq i
  by_cases h : d ∉ i.ideal
  · exact ((P.on_germs d x y).1 i h).trans ((P.on_germs e x y).1 i (a.mp h)).symm
  · exact ((P.on_germs d x y).2 i h).trans ((P.on_germs e x y).2 i (mt a.mpr h)).symm

theorem region_sup (d e : P.Center) : (d ⊔ e).region = d.region ∪ e.region := by
  ext i
  simp only [region, Set.mem_ofPred_eq, Set.mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem region_bot : (⊥ : P.Center).region = ∅ :=
  Set.eq_empty_of_forall_notMem fun i out => out i.ideal.bot_mem

theorem region_top : (⊤ : P.Center).region = Set.univ :=
  Set.eq_univ_of_forall fun i => i.prime.toIsProper.top_notMem

/-- A nonempty basic region must contain some coordinate where there is
a real distinction. Individual points can have a trivial quotient. -/
theorem varies (d : P.Center) (live : d.region.Nonempty) :
    ∃ i ∈ d.region, ∃ x y, P.germ i x ≠ P.germ i y := by
  by_contra! none
  have eq : d = ⊥ := by
    apply Center.ext
    intro x y
    apply P.germ_injective
    funext i
    by_cases h : i ∈ d.region
    · exact none i h _ _
    · exact (P.on_germs d x y).2 i h
  rw [eq, region_bot] at live
  exact Set.not_nonempty_empty live

end Center

namespace Spectrum

theorem finite_of_isolated (sep : ∀ i : P.Spectrum, ∃ d : P.Center, d.region = {i}) :
    Finite P.Spectrum := by
  let I : Order.Ideal P.Center := {
    carrier := {d | d.region.Finite}
    lower' := by
      intro e d le small
      exact (show e.region.Finite from small).subset
        (fun i out a => out (i.ideal.lower le a))
    nonempty' := ⟨⊥, show (⊥ : P.Center).region.Finite by simp [Center.region_bot]⟩
    directed' := by
      intro d hd e he
      exact ⟨d ⊔ e, show (d ⊔ e).region.Finite by
        rw [Center.region_sup, Set.finite_union]
        exact ⟨hd, he⟩, le_sup_left, le_sup_right⟩ }
  have full : (⊤ : P.Center) ∈ I := by
    by_contra bad
    have proper : I.IsProper := Order.Ideal.isProper_iff_ne_top.mpr
      (mt Order.Ideal.top_mem_iff_eq_top.mpr bad)
    obtain ⟨J, sub, maxJ⟩ := proper.exists_le_maximal
    let i : P.Spectrum := ⟨J, maxJ.isPrime⟩
    obtain ⟨d, eq⟩ := sep i
    have mem : i ∈ d.region := eq.symm ▸ Set.mem_singleton _
    exact mem (sub (show d.region.Finite by simp [eq]))
  change (⊤ : P.Center).region.Finite at full
  rwa [Center.region_top, Set.finite_univ_iff] at full

instance [Finite P.Center] : Finite P.Spectrum :=
  Finite.of_injective (fun i : P.Spectrum => (i.ideal : Set P.Center))
    fun _ _ eq => Subtype.ext (Order.Ideal.ext eq)

end Spectrum

variable (P)

/-- Joint realization of every family of individual coordinate values. -/
def FullSpectrum : Prop :=
  ∀ f : P.Spectrum → S, ∃ x, ∀ i, P.germ i x = P.germ i (f i)

variable {P} [Nonempty S]

private theorem FullSpectrum.distinct (h : P.FullSpectrum) :
    ∃ x y, ∀ i, P.germ i x ≠ P.germ i y := by
  have pair (i : P.Spectrum) : ∃ x y, P.germ i x = P.germ i y →
      ∀ a b, P.germ i a = P.germ i b := by
    by_cases same : ∀ a b, P.germ i a = P.germ i b
    · obtain ⟨s⟩ := ‹Nonempty S›
      exact ⟨s, s, fun _ => same⟩
    · push Not at same
      obtain ⟨a, b, ne⟩ := same
      exact ⟨a, b, fun e => (ne e).elim⟩
  choose f g forced using pair
  obtain ⟨x, left⟩ := h f
  obtain ⟨y, right⟩ := h g
  refine ⟨x, y, fun i eq => ?_⟩
  obtain ⟨d, out, agree⟩ := (show i.agree x y from Quotient.exact eq)
  obtain ⟨j, mem, a, b, diff⟩ := d.varies ⟨i, out⟩
  have here : P.germ j x = P.germ j y :=
    Quotient.sound (show j.agree _ _ from ⟨d, mem, agree⟩)
  rw [left, right] at here
  exact diff (forced j here a b)

theorem FullSpectrum.finite (h : P.FullSpectrum) : Finite P.Center := by
  classical
  obtain ⟨x, y, diff⟩ := h.distinct
  have isolated (i : P.Spectrum) : ∃ d : P.Center, d.region = {i} := by
    obtain ⟨z, ok⟩ := h (fun j => if j = i then x else y)
    have here : P.germ i z = P.germ i x := by simpa using ok i
    obtain ⟨d, out, eq⟩ := (show i.agree z x from Quotient.exact here)
    refine ⟨d, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr out)⟩
    intro j mem
    by_contra ne
    have a : P.germ j z = P.germ j x := Quotient.sound (show j.agree _ _ from ⟨d, mem, eq⟩)
    exact diff j (a.symm.trans (by simpa [show j ≠ i from ne] using ok j))
  let _ := Spectrum.finite_of_isolated isolated
  exact Finite.of_injective _ (Center.region_injective (P := P))

theorem fullSpectrum_iff (P : Plant S O A) : P.FullSpectrum ↔ Finite P.Center := by
  refine ⟨FullSpectrum.finite, fun h f => ?_⟩
  let _ := Fintype.ofFinite P.Spectrum
  obtain ⟨x, ok⟩ := P.finite_states Finset.univ f
  exact ⟨x, fun i => ok i (Finset.mem_univ _)⟩

end Rati.Physics.Embedded.Plant
