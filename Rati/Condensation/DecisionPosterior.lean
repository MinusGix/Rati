/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DecisionEntropy
import Rati.Condensation.AgreementEntropy
import Rati.Learning.Randomization

/-!
# The law of the posterior determines the decision sets

For comparable experiments, equality of conditional state entropy
already pins this whole law. A single full-support prior suffices.
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

variable {E F G S T : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype S] [Fintype T]
    {μ : Law E} {ν : Law F} {ρ : Law G} {z : F → E} {p : G → E} {s : F → S} {t : G → T}
    {h : ν.Push μ z} {g : ρ.Push μ p}

omit [Fintype S] [Fintype T] [Fintype E] in
theorem posterior_of_joint {q : G → S}
    (e : ν.SameLaw (fun i => (z i, s i)) ρ (fun i => (p i, q i))) :
    ν.SameLaw (ν.posterior z s ∘ s) ρ (ρ.posterior p q ∘ q) := by
  have a : ν.SameLaw s ρ q := e.map Prod.snd
  have u : ν.posterior z s = ρ.posterior p q := by
    funext b x
    rw [posterior,posterior,e,a]
  rw [u]
  exact a.map _

/-- Equality in data processing forces the posterior to survive
the simulation, including any splitting of an output label. -/
theorem posterior_of_entropy_eq (a : (h.observe s).BlackwellDominates (g.observe t))
    (e : ν.given z s = ρ.given p t) :
    ν.SameLaw (ν.posterior z s ∘ s) ρ (ρ.posterior p t ∘ t) := by
  obtain ⟨K,u⟩ := a
  obtain ⟨J,i,τ,d,w,b⟩ := h.simulate_rule s K
  let m := ν.prod τ
  let x : F × J → E := z ∘ Prod.fst
  let y : F × J → S × J := Prod.map s id
  have l : m.SameLaw (fun a => (x a,s a.1)) ν (fun a => (z a,s a)) :=
    (ν.prod_fst τ).mass (fun a => (z a,s a))
  have r : m.SameLaw (fun a => (x a,d (y a))) ρ (fun a => (p a,t a)) :=
    joint_of_observe (w.trans u)
  have c : m.given x y = ν.given z s := b z
  have L := (m.given_eq_iff_posterior x (f := s ∘ Prod.fst) (g := y)
    (fun _ _ k => congrArg Prod.fst k)).mp (c.trans (SameLaw.given l).symm)
  have R := (m.given_eq_iff_posterior x (f := d ∘ y) (g := y)
    (fun _ _ k => congrArg d k)).mp ((c.trans e).trans (SameLaw.given r).symm)
  have v : m.posterior x (s ∘ Prod.fst) ∘ (s ∘ Prod.fst) =
      m.posterior x (d ∘ y) ∘ (d ∘ y) :=
    funext fun a => funext fun j => (L a j).symm.trans (R a j)
  intro q
  exact ((posterior_of_joint l q).symm.trans (congrArg (fun f => m.mass f q) v)).trans
    (posterior_of_joint r q)

theorem posterior_law (a : (h.observe s).decisions = (g.observe t).decisions) :
    ν.SameLaw (ν.posterior z s ∘ s) ρ (ρ.posterior p t ∘ t) :=
  posterior_of_entropy_eq (Channel.decisions_eq.mp a).1 (state_entropy_eq a)

theorem dominates_of_law
    (a : ν.SameLaw (ν.posterior z s ∘ s) ρ (ρ.posterior p t ∘ t)) :
    (h.observe s).BlackwellDominates (g.observe t) := by
  have : Nonempty T := ρ.nonempty.map t
  rw [← Channel.simulates_zero,Channel.optimum_iff le_rfl]
  intro u
  rw [observe_optimum,observe_optimum,zero_mul,add_zero]
  exact (a.expect (μ.posteriorValue u)).symm.le

theorem decisions_iff_posterior :
    (h.observe s).decisions = (g.observe t).decisions ↔
      ν.SameLaw (ν.posterior z s ∘ s) ρ (ρ.posterior p t ∘ t) :=
  ⟨posterior_law,fun a => Channel.decisions_eq.mpr ⟨dominates_of_law a,dominates_of_law a.symm⟩⟩

theorem recover_iff (a : (h.observe s).BlackwellDominates (g.observe t)) :
    (g.observe t).BlackwellDominates (h.observe s) ↔ ν.given z s = ρ.given p t :=
  ⟨fun b => state_entropy_eq (Channel.decisions_eq.mpr ⟨a,b⟩),
    fun e => dominates_of_law (posterior_of_entropy_eq a e).symm⟩

end Rati.Condensation.Law.Push
