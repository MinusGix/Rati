/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessRepresentation

/-!
# One claim detects order completeness

For a nonempty bounded set S of field elements, constrain one claim to be
above every element of S and below every upper bound of S. Every finite
family of these constraints holds throughout a nonempty interval. A
decided cut world always respects all of them. Reading it as an ordinary
profile would give a least upper bound of S.

This equivalence uses neither the Archimedean axiom nor an ambient
completion of the field.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonempty population respecting a cone exhibits a scalar profile.
Cash consistency rules out an empty population. -/
theorem no_worlds {C : QuoteCone Φ R} (ok : Coherent C)
    (missing : ¬ (profiles C).Nonempty) (s : Set World) (eval : World → Φ → R) :
    bounds s eval ≠ C := by
  rintro rfl
  rcases s.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact zero_lt_one.not_ge ((ok.cash 1).mp (by simp))
  exact missing ⟨eval w, fun _ _ h => h w hw⟩

namespace Endpoint

/-- The price can be anywhere in one of the finite intersections of
a lower demand from S and an upper demand from its upper bounds. -/
private def intervals (S : Set R) : QuoteCone Unit R :=
  {z | ∃ a ∈ S, ∃ b ∈ upperBounds S,
    z ∈ bounds (Set.Icc a b) (fun x (_ : Unit) => x)}

variable {S : Set R}

private theorem coherent (live : S.Nonempty) (cap : BddAbove S) :
    Coherent (intervals S) where
  cash t := by
    constructor
    · rintro ⟨a, ha, b, hb, valid⟩
      simpa using mem_bounds.mp valid a (Set.left_mem_Icc.mpr (hb ha))
    intro h
    obtain ⟨a, ha⟩ := live
    obtain ⟨b, hb⟩ := cap
    exact ⟨a, ha, b, hb, by simp [h]⟩
  add := by
    rintro q r u v ⟨a, ha, b, hb, h⟩ ⟨c, hc, d, hd, k⟩
    have lower : max a c ∈ S := by rcases max_choice a c with eq | eq <;> rwa [eq]
    have upper : min b d ∈ upperBounds S := fun _ hx => le_min (hb hx) (hd hx)
    refine ⟨_, lower, _, upper, mem_bounds.mpr fun x hx => ?_⟩
    rw [value_add]
    have l := max_le_iff.mp hx.1
    have u' := le_min_iff.mp hx.2
    exact add_le_add (h x ⟨l.1, u'.1⟩) (k x ⟨l.2, u'.2⟩)
  scale := by
    rintro q t ⟨a, ha, b, hb, h⟩ c hc
    refine ⟨a, ha, b, hb, mem_bounds.mpr fun x hx => ?_⟩
    rw [value_smul]
    exact mul_le_mul_of_nonneg_left (h x hx) hc

private theorem bounded (live : S.Nonempty) (cap : BddAbove S) :
    OrderUnit (intervals S) := by
  obtain ⟨a, ha⟩ := live
  obtain ⟨b, hb⟩ := cap
  have unit : OrderUnit (bounds (Set.Icc a b) (fun x (_ : Unit) => x)) := by
    apply (orderUnit_iff _).mpr
    refine fun _ => ⟨max (-a) b, fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
    · exact (neg_le.mp (le_max_left (-a) b)).trans hx.1
    exact hx.2.trans (le_max_right _ _)
  exact unit.mono fun _ h => ⟨a, ha, b, hb, h⟩

/-- All scalar readings of this cut world realize the specified supremum. -/
theorem encode (live : S.Nonempty) (cap : BddAbove S) :
    ∃ w : CutWorld Unit R, ∀ p ∈ profiles w.cone, IsLUB S (p ()) := by
  obtain ⟨w, hw⟩ := cutModels_nonempty (coherent live cap) (bounded live cap)
  refine ⟨w, fun p hp => ?_⟩
  let q : Portfolio Unit R := Finsupp.single () 1
  constructor
  · intro a ha
    obtain ⟨b, hb⟩ := cap
    have lo : (q, a) ∈ intervals S :=
      ⟨a, ha, b, hb, mem_bounds.mpr (fun x hx => by simpa [q] using hx.1)⟩
    simpa [q] using hp _ _ (hw lo)
  intro b hb
  obtain ⟨a, ha⟩ := live
  have hi : (-q, -b) ∈ intervals S :=
    ⟨a, ha, b, hb, mem_bounds.mpr (fun x hx => by simpa [q] using hx.2)⟩
  simpa [q] using hp _ _ (hw hi)

end Endpoint

/-- One claim and decided evidence already require the whole
least-upper-bound principle. -/
theorem complete_iff :
    HasSuprema R ↔ ∀ w : CutWorld Unit R, (profiles w.cone).Nonempty := by
  refine ⟨fun lub w => w.regular.nonempty lub, fun realize S live cap => ?_⟩
  obtain ⟨w, limit⟩ := Endpoint.encode live cap
  obtain ⟨p, hp⟩ := realize w
  exact ⟨p (), limit p hp⟩

/-- Even if the only demand is *some* scalar representation of each
one-claim stream, the field has to be complete. -/
theorem representation_iff_complete :
    (∀ A : ℕ → QuoteCone Unit R, Monotone A → (∀ n, Regular (A n)) →
      ∃ W : WorldStream (Unit → R), cuts W id = A) ↔ HasSuprema R := by
  constructor
  · intro realize
    apply complete_iff.mpr
    intro w
    obtain ⟨W, h⟩ := realize (fun _ => w.cone) monotone_const (fun _ => w.regular)
    by_contra missing
    exact no_worlds w.regular.ok missing (W.atDay 0) id (congrFun h 0)
  intro lub A mono reg
  exact ⟨_, models_exact A mono reg lub⟩

end Rati.LogicalInduction.Worldless
