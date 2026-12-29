/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.BudgetMinimum
import Rati.Condensation.QueryTests
import Rati.Condensation.RepeatedStates
import Rati.Condensation.TaggedSignals
import Rati.Condensation.GrossAccount

/-!
# Mixing experiments at different source laws

An auxiliary can carry the component name. Its additional
one-letter information cost is at most the information the
name carries about the source, with credit for what each
coalition already knows. Components may omit arbitrary states.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function ProbDist

variable {E X D J : Type} [Fintype E] [Fintype D] [Fintype J]
    {A : J → Type} [∀ j, Fintype (A j)] {τ : Law J} {κ : ∀ j, Law (A j)}
    {p : ∀ j, A j → E} {μ : Law E} {K : Channel E D ℝ} {t : ℝ}
    {x : Bool → E → X} {b : J → Option Bool → ℝ}

theorem mixed_information {B Y : Type} [Fintype B] {ρ : Law B} {ν : Law E}
    {z : B → E} (h : ρ.Push ν z) (q : B → X) (u : E → Y) :
    ν.H u ≤ ν.H id - ρ.given z q + ρ.given (u ∘ z) q := by
  have k := ρ.given_le q (f := u ∘ z) (g := z) (fun _ _ a => congrArg u a)
  have y : ρ.H z = ν.H id := h.H id
  linarith only [k,y,h.H u,ρ.given_swap q z,ρ.given_swap q (u ∘ z)]

theorem mixed_budgets
    (mix : (τ.compound κ).Push μ (fun a => p a.1 a.2))
    (c : ∀ j, b j ∈ Budgets (κ j) (fun i => x i ∘ p j) (onStates K (p j)) t) :
    (fun i => μ.H id + τ.p.expect (fun j => b j i +
        accountBase (κ j) (fun k => x k ∘ p j) i - (κ j).H (p j)) - accountBase μ x i) ∈
      Budgets μ x K t := by
  classical
  choose F B iF iB ν z q h cost R read using fun j => budgets_design.mp (c j)
  let σ := τ.compound ν
  let e := fun a : Σ j, F j => p a.1 (z a.1 a.2)
  have push : σ.Push μ e := by
    intro u
    rw [compound_mass,← mix u,compound_mass]
    exact τ.p.expect_congr fun j => (h j).mass (p j) u
  let d : Channel (Σ j, B j) D ℝ := ⟨fun a => R a.1 a.2⟩
  refine budgets_design.mpr ⟨_,_,inferInstance,inferInstance,σ,e,tagged q,push,?_,d,?_⟩
  · intro i
    have eq {Y : Type} (y : E → Y) :
        σ.given (y ∘ e) (tagged q) =
          τ.p.expect (fun j => (ν j).given ((y ∘ p j) ∘ z j) (q j)) :=
      τ.tagged_given _ _ _
    have l := τ.p.expect_mono fun j => add_le_add (cost j i)
      (mixed_information (h j) (q j) (p j))
    have k : σ.given e (tagged q) =
        τ.p.expect (fun j => (ν j).given (p j ∘ z j) (q j)) := τ.tagged_given _ _ _
    cases i <;> simp only [costs,accountBase,eq,k,expect_sub,expect_add] at l ⊢ <;>
      linarith only [l]
  apply (Channel.safeTests_iff μ.p μ.pos).mp
  intro l ok
  rw [← push.decoded_expect,compound_expect]
  refine (τ.p.expect_mono fun j => ?_).trans_eq (τ.p.expect_const 0)
  have u := (Channel.safeTests_iff (κ j).p (κ j).pos).mpr (read j)
    (l ∘ p j) (fun a => ok (p j a))
  exact ((h j).decoded_expect (q j) (R j) (l ∘ p j)).trans_le u

end Rati.Condensation.TwoReader.Experiment
