/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskTransfer
import Rati.Condensation.MaskRounding

/-!
# A fixed finite decision region indexed by the observable probability table
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E D F X J A : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype J]
  {μ : Law D} {ν : Law F} {p : D → E} {q : F → E}
  {x : Bool → E → X} {loss : J → X × X → A → ℝ} {v : ℝ} {t : J → ℝ}

/-- A single family of plans works across all choices of support,
including multiple hidden positions at the same observation. -/
theorem meets_at :
    Meets μ (fun i => x i ∘ p) loss v t ↔ ∃ c ≤ v, (c,t) ∈ profilesAt (μ.mass p) x loss := by
  constructor
  · classical
    intro k
    obtain ⟨ρ,h⟩ := μ.to_range p
    let j : range p → E := Subtype.val
    have law : μ.mass p = ρ.mass j := funext (h.mass j)
    have a : Meets ρ (fun i => x i ∘ j) loss v t :=
      forget (x := fun i => x i ∘ j) h (fun _ _ _ e => e) (info_pull h _).le
        (fun _ _ _ => rfl) k
    obtain ⟨c,b,g⟩ := a.small
    rw [law]
    exact ⟨c,b,Small.profile_on Subtype.val_injective g⟩
  rintro ⟨c,b,k⟩
  exact meets_iff.mpr ⟨c,b,(small_of_profile k).profile⟩

/-- Read back each of the two coordinates of the table. -/
def coordinate (i : Bool) (z : X × X) := if i then z.2 else z.1

omit [Fintype D] in
theorem coordinate_reports (y : Bool → D → X) :
    (fun i => coordinate i ∘ reports y) = y := by
  funext i w
  cases i <;> rfl

theorem meets_table [Fintype X] {y : Bool → D → X} :
    Meets μ y loss v t ↔ ∃ c ≤ v, (c,t) ∈ profilesAt (μ.mass (reports y)) coordinate loss := by
  rw [← meets_at,coordinate_reports]

omit [Fintype J] in
theorem meets_of_joint [Finite X] [Finite J] {y : Bool → D → X} {z : Bool → F → X}
    (same : μ.mass (reports y) = ν.mass (reports z)) :
    Meets μ y loss v t ↔ Meets ν z loss v t := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite J
  rw [meets_table,meets_table,same]

end Rati.Condensation.TwoReader.Private
