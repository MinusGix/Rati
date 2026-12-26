/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDisclosure

/-!
# Realizing one or two private event probabilities

A binary law suffices for an arbitrary single probability. A common
three-point law supplies any pair by nesting the two events.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set

namespace Priority

/-- Two ordered event probabilities can be realized by one law on
three points. The two marked sets are nested. -/
theorem ternary {q r : ℝ} (hq : 0 < q) (lt : q < r) (hr : r < 1) :
    ∃ (μ : Law (Option Bool)) (u v : Option Bool → Bool),
      μ.mass u true = q ∧ μ.mass v true = r := by
  let w : Option Bool → ℝ
    | none => q
    | some false => r - q
    | some true => 1 - r
  have pos : ∀ i, 0 < w i := by
    rintro (_ | (_ | _)) <;> simp only [w] <;>
      linarith only [hq,lt,hr]
  let μ : Law (Option Bool) := {
    p := {
      prob := w
      nonneg := fun i => (pos i).le
      sum_eq_one := by rw [Fintype.sum_option, Fintype.sum_bool]; simp [w] }
    pos := pos }
  let u := fun i : Option Bool => i.isNone
  let v := fun i : Option Bool => i != some true
  have a : μ.mass u true = q := by
    simp [Law.mass, u, μ, w]
  have b : μ.mass v true = r := by
    simp [Law.mass, Fintype.sum_option, v, μ, w]
  exact ⟨μ,u,v,a,b⟩

end Priority

open Priority

namespace Weak

/-- The mask law has a subset of probability q. -/
def HasEvent {U : Type} [Fintype U] (μ : Law U) (q : ℝ) : Prop := ∃ u : U → Bool, μ.mass u true = q

namespace HasEvent

variable {U : Type} [Fintype U] (μ : Law U) {q r : ℝ}

theorem empty : HasEvent μ 0 := ⟨fun _ => false,by simp [Law.mass]⟩

theorem full : HasEvent μ 1 := ⟨fun _ => true,by simp [Law.mass,μ.p.sum_eq_one]⟩

theorem binary (h : q ∈ Icc (0 : ℝ) 1) : ∃ μ : Law Bool, HasEvent μ q := by
  rcases h.1.eq_or_lt with e|a
  · exact ⟨uniform Bool,e ▸ empty _⟩
  rcases h.2.eq_or_lt with e|b
  · exact ⟨uniform Bool,e.symm ▸ full _⟩
  exact ⟨coin q a b,id,by simp [Law.mass,coin]⟩

theorem three (h : q ∈ Icc (0 : ℝ) 1) : ∃ μ : Law (Option Bool), HasEvent μ q := by
  rcases h.1.eq_or_lt with e|a
  · exact ⟨uniform _,e ▸ empty _⟩
  rcases h.2.eq_or_lt with e|b
  · exact ⟨uniform _,e.symm ▸ full _⟩
  obtain ⟨τ,u,_,hu,_⟩ := ternary a (r := (q+1)/2) (by linarith) (by linarith)
  exact ⟨τ,u,hu⟩

private theorem ordered (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (le : q ≤ r) :
    ∃ μ : Law (Option Bool), HasEvent μ q ∧ HasEvent μ r := by
  rcases le.eq_or_lt with e|lt
  · obtain ⟨τ,h⟩ := three hq
    exact ⟨τ,h,e ▸ h⟩
  rcases hq.1.eq_or_lt with e|a
  · obtain ⟨τ,h⟩ := three hr
    exact ⟨τ,e ▸ empty _,h⟩
  rcases hr.2.eq_or_lt with e|b
  · obtain ⟨τ,h⟩ := three hq
    exact ⟨τ,h,e.symm ▸ full _⟩
  obtain ⟨τ,u,v,hu,hv⟩ := ternary a lt b
  exact ⟨τ,⟨u,hu⟩,⟨v,hv⟩⟩

/-- A common law for the two desired probabilities, even if they
coincide or either is at an endpoint. -/
theorem common (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ μ : Law (Option Bool), HasEvent μ q ∧ HasEvent μ r := by
  rcases le_total q r with le|le
  · exact ordered hq hr le
  obtain ⟨τ,h⟩ := ordered hr hq le
  exact ⟨τ,h.symm⟩

end HasEvent
end Weak

end Rati.Condensation.NoisyParity.Masks
