/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ObservationInformation
import Rati.Condensation.SignedLift
import Rati.Condensation.ChargeOffset

/-!
# Sampling a fixed conditional law at new inputs

The inputs may come from a different space, and they may omit
letters. The conditional surprise of every downstream label
is preserved exactly on the resulting extension.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

open ProbDist

variable {E F D B : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {p : F → E}

theorem Push.transport_rows (h : ν.Push μ p) (ρ : Law D) (u : D → E) :
    ∃ (G : Type) (_ : Fintype G) (ξ : Law G) (z : G → D) (y : G → F),
      ∃ k : ξ.Push ρ z, (∀ a, p (y a) = u (z a)) ∧
      (∀ g, ξ.p.expect (g ∘ y) = ρ.p.expect (fun a => (h.conditional (u a)).expect g)) ∧
      ∀ {S : Type} [Fintype S] (s : F → S),
        ξ.given (s ∘ y) z = ξ.p.expect (ν.charge s p ∘ y) ∧
          ∀ i, k.observe (s ∘ y) i = h.observe s (u i) := by
  classical
  let K : Channel D F ℝ := ⟨h.conditional.kernel ∘ u⟩
  obtain ⟨G,_,ξ,z,y,k,obs⟩ := ρ.realize_channel K
  have same (a : G) : p (y a) = u (z a) := by
    have l := ξ.posterior_pos y z a
    rw [← k.observe_row,obs] at l
    by_contra ne
    simp [K,conditional,ne] at l
  refine ⟨G,_,ξ,z,y,k,same,fun g => ?_,fun {S} _ s => ?_⟩
  · have eq (a : F) : ξ.mass y a = ∑ i, ρ.p i * h.conditional (u i) a := by
      rw [← k.marginal,obs,Channel.marginal_apply]
      rfl
    rw [comp_def,ProbDist.expect,← ξ.group_on y Finset.univ (fun a => Finset.mem_univ _) g]
    simp only [eq,Finset.sum_mul,ProbDist.expect,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have law (a : G) (b : S) : ξ.posterior (s ∘ y) z (z a) b = ν.posterior s p (p (y a)) b := by
    rw [← k.observe_row,← h.observe_row,← k.observe_map y s,obs,same]
    rfl
  refine ⟨?_,fun i => ?_⟩
  · rw [ξ.given_log]
    exact ξ.p.expect_congr fun a => by rw [law,comp_apply,comp_apply,charge_log]
  rw [← k.observe_map y s,obs]
  rfl

theorem Push.transport (h : ν.Push μ p) (ρ : Law D) (u : D → E) :
    ∃ (G : Type) (_ : Fintype G) (ξ : Law G) (z : G → D) (y : G → F),
      ξ.Push ρ z ∧ (∀ a, p (y a) = u (z a)) ∧
      (∀ g, ξ.p.expect (g ∘ y) = ρ.p.expect (fun a => (h.conditional (u a)).expect g)) ∧
      ∀ {S : Type} [Fintype S] (s : F → S),
        ξ.given (s ∘ y) z = ξ.p.expect (ν.charge s p ∘ y) := by
  obtain ⟨G,_,ξ,z,y,k,b,m,t⟩ := h.transport_rows ρ u
  exact ⟨G,_,ξ,z,y,k,b,m,fun {_} _ s => (t s).1⟩

theorem Push.conditional_word (h : ν.Push μ p) (n : ℕ) (w : Fin n → E) :
    (h.iid n).conditional w = ProbDist.pi (fun i => h.conditional (w i)) := by
  classical
  ext a
  simp [conditional,Law.iid_apply,word,ProbDist.pi_apply,Finset.prod_ite_zero,
    Finset.prod_div_distrib,funext_iff]

end Rati.Condensation.Law
