/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedConductor
import Rati.Condensation.InteriorValues
import Rati.Condensation.RecurringValue

/-!
# The nonconstant bits at any finite order

With at least one input hidden, the candidates are algebraic.
The same open intervals at the same embeddings apply at every
finite order. Only the additive restrictions change.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set TwoReader.Experiment
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ} {x : ℝ}

/-- Algebraic biases admitting the strict signs for both outcomes. -/
def eligible (σ : Law E) :=
  {x : ℝ | IsAlgebraic ℚ x ∧ Positive σ x ∧ Positive σ (1-x)}

/-- Isolate a nonconstant bit from any r inputs on some word. -/
def finiteBits (σ : Law E) (r : ℕ) :=
  {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ ∃ n, σ.IsolatedEvent n r x}

theorem Positive.pos (a : Positive σ x) : 0 < x :=
  a.choose_spec (sourceRing σ).subtype fun i => (σ.pos i).le

theorem eligible_inside (h : x ∈ eligible σ) : x ∈ Ioo (0 : ℝ) 1 :=
  ⟨h.2.1.pos,sub_pos.mp h.2.2.pos⟩

theorem algebraic_generates (σ : Law E) : Generates (sourceRing σ) (algebraicField σ) := by
  apply Subfield.closure_le.mpr
  intro y h
  exact Subfield.subset_closure ⟨h.1,algebraicField_mem h.1 h.2⟩

theorem eligible_interior (σ : Law E) :
    eligible σ = interiorValues (sourceRing σ) (algebraicField σ)
      (visibleEmbeddings σ (algebraicField σ)) := by
  ext y
  constructor
  · rintro ⟨a,p,q⟩
    have m := p.mem
    have f := algebraicField_mem m a
    exact ⟨m,f,((interior_iff_visible (algebraic_generates σ) f).mp ⟨p,q⟩).2⟩
  rintro ⟨m,f,t⟩
  exact ⟨(algebraicField_spec f).2,
    (interior_iff_visible (algebraic_generates σ) f).mpr ⟨m,t⟩⟩

theorem eligible_of_event (b : x ∈ finiteBits σ r) (a : IsAlgebraic ℚ x) :
    x ∈ eligible σ := by
  obtain ⟨p,n,t⟩ := b
  obtain ⟨_,v⟩ := (event_toss p).mp t
  exact ⟨a,positive_of_event t p.1 a,positive_of_event (row_event v false) (sub_pos.mpr p.2)
    (isAlgebraic_one.sub a)⟩

theorem finiteBits_signed (b : x ∈ finiteBits σ r) : Signed σ r x :=
  signed_of_event b.2.choose_spec

theorem finiteBits_of_signed (m : Mixed σ) (a : x ∈ eligible σ) (s : Signed σ r x) :
    x ∈ finiteBits σ r := by
  have h := eligible_inside a
  have c (i : Bool) :
      Signed σ r ((TwoReader.toss x h).p i) ∧ Positive σ ((TwoReader.toss x h).p i) := by
    cases i
    · exact ⟨sub_mem (one_mem (signedRing σ r)) s,a.2.2⟩
    exact ⟨s,a.2.1⟩
  obtain ⟨n,f,u⟩ := Sampling.realize (κ := TwoReader.toss x h) m
    (fun i => (c i).1) (fun i => (c i).2)
  exact ⟨h,n,(event_toss h).mpr ⟨f,u⟩⟩

theorem finiteBits_iff (m : Mixed σ) (l : 1 ≤ r) :
    x ∈ finiteBits σ r ↔ x ∈ eligible σ ∧ Signed σ r x :=
  ⟨fun b => ⟨eligible_of_event b ((finiteBits_signed b).algebraic l),finiteBits_signed b⟩,
    fun a => finiteBits_of_signed m a.1 a.2⟩

theorem finiteBits_interior (m : Mixed σ) (l : 1 ≤ r) :
    finiteBits σ r = interiorValues (signedRing σ r) (algebraicField σ)
      (visibleEmbeddings σ (algebraicField σ)) := by
  ext y
  rw [finiteBits_iff m l,eligible_interior]
  exact ⟨fun ⟨a,s⟩ => ⟨s,a.2⟩,fun ⟨s,t⟩ => ⟨⟨Signed.mem s,t⟩,s⟩⟩

end Rati.Condensation.Law.Marginal.Arithmetic
