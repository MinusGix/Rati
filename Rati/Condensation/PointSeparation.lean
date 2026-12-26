/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-! # Separating point supports by exchanging marked points

These two Fubini steps apply to conditional laws of the parts of a cloud.
See docs/PARITY_LATENT.md for the choice of sections.
-/

@[expose] public section
namespace Rati.Condensation.Latent
open MeasureTheory

variable {X R S : Type} [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace S]
  {μ : Measure X} [SFinite μ]

/-- With the two remainders fixed, a unique decision cannot accept both
orders of the two distinguished points. The conditional supports can
therefore overlap only on a null set. -/
theorem swap_null (A B : X → Prop) (win : X → X → Prop)
    (meas : MeasurableSet {z : X × X | A z.1 → B z.2 → win z.1 z.2})
    (rect : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, A x → B y → win x y)
    (uniq : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, win x y → win y x → False) :
    ∀ᵐ x ∂μ, ¬ (A x ∧ B x) := by
  have rev := (Measure.ae_ae_comm (p := fun x y => A x → B y → win x y) meas).mp rect
  by_contra bad
  apply bad
  filter_upwards [rect, rev, uniq] with x h h' u
  rintro ⟨a, b⟩
  apply bad
  filter_upwards [h, h', u] with y f g t
  exact fun p => t (f a p.2) (g p.1 b)

/-- Turn null intersections for almost every pair of contexts into
disjoint point supports. The predicates in the conclusion say that a
point occurs on a positive-measure set of remainders. -/
theorem point_separation {ρ : Measure R} {σ : Measure S} [SFinite ρ] [SFinite σ]
    (A : R → X → Prop) (B : S → X → Prop)
    (meas : MeasurableSet {z : (R × S) × X | ¬ (A z.1.1 z.2 ∧ B z.1.2 z.2)})
    (sections : ∀ᵐ r ∂ρ.prod σ, ∀ᵐ x ∂μ, ¬ (A r.1 x ∧ B r.2 x)) :
    ∀ᵐ x ∂μ, ¬ ((¬ ∀ᵐ r ∂ρ, ¬ A r x) ∧ (¬ ∀ᵐ s ∂σ, ¬ B s x)) := by
  have h := (Measure.ae_ae_comm (p := fun (r : R × S) x => ¬ (A r.1 x ∧ B r.2 x)) meas).mp sections
  filter_upwards [h] with x hx
  rintro ⟨a, b⟩
  apply a
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with r hr
  intro ar
  exact b (hr.mono fun s hs bs => hs ⟨ar, bs⟩)

end Rati.Condensation.Latent
