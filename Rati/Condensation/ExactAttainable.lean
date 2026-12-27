/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeCost
import Rati.Condensation.Attainable
import Rati.Condensation.SmallReadout

/-!
# Exact simultaneous views at every attainable price

For an arbitrary finite experiment, a single-letter forecast
that can simulate the target at the budget suffices. Publish the
common part of source and target, then use the independent tapes
inside each component. No lower bound on transition probabilities
or equality of posterior divergences is required.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal.Tape

variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v a : ℝ}

theorem ExactAt.mono (h : ExactAt μ x K v) (l : v ≤ a) : ExactAt μ x K a := by
  intro ε e
  obtain ⟨δ,b,f⟩ := h ε e
  exact ⟨δ,b,fun n r p k => (f n r p k).mono (add_le_add l le_rfl) le_rfl⟩

theorem presentation_of_read {F B : Type} [Fintype F] {ν : Law F} {p : F → E}
    (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) {t : F → D}
    (d : Function.FactorsThrough t q) :
    ∃ (J A U : Type) (_ : Fintype J) (_ : Fintype A) (_ : Fintype U)
      (σ : Law J) (ξ : Law A) (κ : Law U) (z : J × A → E) (w : J × A → D)
      (f : J × A → B) (y : J → A → U → A) (b : J → A → U → B) (s : (σ.prod ξ).Push μ z),
      Presentation ξ κ z w f y b ∧ s.observe w = h.observe t ∧ price x s f = price x h q := by
  obtain ⟨J,A,i,k,σ,ξ,u,r⟩ := components ν p t
  let z := p ∘ u
  let w := t ∘ u
  let f := q ∘ u
  have a : Function.FactorsThrough w f := fun _ _ e => d e
  obtain ⟨U,j,κ,y,b,c⟩ := bridges ξ (sectionAt z) (sectionAt w) (sectionAt f)
    r.fibre (fun _ _ _ e => d e)
  have l : Presentation ξ κ z w f y b := ⟨r.left,r.right,a,c⟩
  have s : (σ.prod ξ).Push μ z := r.push.comp h
  have o : s.observe w = h.observe t :=
    SameLaw.observe (fun v => r.push.mass (fun a => (p a,t a)) v) s h
  have g (i : Bool) : (σ.prod ξ).given (x i ∘ z) f = ν.given (x i ∘ p) q :=
    r.push.given (x i ∘ p) q
  have e : (σ.prod ξ).given z f = ν.given p q := r.push.given p q
  have m : price x s f = price x h q := by
    rw [price_rates,price_rates]
    simp only [e,g]
  exact ⟨J,A,U,i,k,j,σ,ξ,κ,z,w,f,y,b,s,l,o,m⟩

theorem exact_of_read {F B : Type} [Fintype F] {ν : Law F} {p : F → E}
    (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) {t : F → D}
    (d : Function.FactorsThrough t q) : ExactAt μ x (h.observe t) (price x h q) := by
  obtain ⟨J,A,U,i,k,j,σ,ξ,κ,z,w,f,y,b,s,l,o,m⟩ := presentation_of_read x h q d
  rw [← o,← m]
  exact l.exactAt σ s x

theorem Dominated.with_label (a : Dominated μ x K v) :
    ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
      (p : F → E) (q : F → B) (t : F → D) (h : ν.Push μ p),
      price x h q ≤ v ∧ Function.FactorsThrough t q ∧ h.observe t = K := by
  obtain ⟨F,B,i,j,ν,p,q,h,d,b,e⟩ := a.readout
  exact ⟨F,B,i,j,ν,p,q,d ∘ q,h,b,fun _ _ k => congrArg d k,e⟩

theorem Dominated.exactAt (a : Dominated μ x K v) : ExactAt μ x K v := by
  obtain ⟨F,B,i,j,ν,p,q,t,h,b,d,rfl⟩ := a.with_label
  exact (exact_of_read x h q d).mono b

theorem exact_iff_dominated [Nonempty D] :
    ExactAt μ x K v ↔ Dominated μ x K v :=
  ⟨fun h => attainable_iff.mp h.attainable,Dominated.exactAt⟩

theorem exact_iff_attainable [Nonempty D] :
    ExactAt μ x K v ↔ Attainable μ x K v :=
  exact_iff_dominated.trans attainable_iff.symm

end Rati.Condensation.TwoReader.Experiment
