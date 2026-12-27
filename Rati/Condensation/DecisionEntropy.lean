/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SimulatedSignal
import Rati.Condensation.ObservationProjection
import Rati.Learning.Decisions

/-!
# Conditional entropy as an invariant of the decision sets

Simulate a coarser experiment with an independent seed, then forget
both the original observation and the seed. This works for every
function of the state and for different underlying probability spaces.
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

variable {E X F G S T : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype S] [Fintype T]
    {μ : Law E} {ν : Law F} {ρ : Law G} {z : F → E} {p : G → E} {s : F → S} {t : G → T}
    {h : ν.Push μ z} {g : ρ.Push μ p}

theorem joint_of_observe {u : G → S} (e : h.observe s = g.observe u) :
    ν.SameLaw (fun a => (z a,s a)) ρ (fun a => (p a,u a)) := by
  rintro ⟨x,y⟩
  rw [← h.observe_mass,← g.observe_mass,e]

theorem entropy_le (a : (h.observe s).BlackwellDominates (g.observe t)) (x : E → X) :
    ν.given (x ∘ z) s ≤ ρ.given (x ∘ p) t := by
  obtain ⟨K,e⟩ := a
  obtain ⟨T,i,τ,d,w,b⟩ := h.simulate_rule s K
  have y := joint_of_observe (w.trans e)
  have u : (ν.prod τ).given ((x ∘ z) ∘ Prod.fst) (d ∘ Prod.map s id) =
      ρ.given (x ∘ p) t := SameLaw.given (y.map (Prod.map x id))
  rw [← b (x ∘ z),← u]
  exact (ν.prod τ).given_le _ (fun _ _ l => congrArg d l)

theorem entropy_eq (a : (h.observe s).decisions = (g.observe t).decisions) (x : E → X) :
    ν.given (x ∘ z) s = ρ.given (x ∘ p) t :=
  le_antisymm (entropy_le (Channel.decisions_eq.mp a).1 x)
    (entropy_le (Channel.decisions_eq.mp a).2 x)

theorem state_entropy_eq (a : (h.observe s).decisions = (g.observe t).decisions) :
    ν.given z s = ρ.given p t := entropy_eq a id

end Rati.Condensation.Law.Push
