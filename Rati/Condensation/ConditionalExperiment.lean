/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ChangePrior
import Rati.Condensation.PosteriorBound
import Rati.Learning.Payoff

/-!
# Conditional experiments and their decision values
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Rati.Math

variable {X F S A : Type} [Fintype X] [Fintype F] [Fintype S]
  {μ : Law X} {ν : Law F} {p : F → X}

namespace Push

variable (h : ν.Push μ p) (s : F → S)

open Classical in
/-- Look at the observation s on the original extension given
the hidden state. The conditional channel is unchanged by replacing
the marginal law of the hidden state. -/
def observe : Channel X S ℝ := (Channel.ofDet s).comp h.conditional

theorem observe_apply (x : X) (b : S) :
    h.observe s x b = ν.mass (fun a => (p a,s a)) (x,b) / μ.p x := by
  classical
  rw [observe,Channel.comp_apply,Law.mass,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases u : p a = x <;> by_cases v : s a = b <;>
    simp [conditional,u,v,Ne.symm]

theorem observe_mass (x : X) (b : S) :
    μ.p x * h.observe s x b = ν.mass (fun a => (p a,s a)) (x,b) := by
  rw [h.observe_apply,mul_div_cancel₀ _ (μ.pos x).ne']

theorem observe_payoff (u : X → A → ℝ) (d : S → A) :
    (h.observe s).payoff u d =
      ν.p.expect (fun a => u (p a) (d (s a)) / μ.p (p a)) := by
  classical
  have k (x : X) : (h.observe s x).expect (fun y => u x (d y)) =
      (h.conditional x).expect (fun a => u x (d (s a))) := by
    rw [observe,Channel.comp]
    simp [ProbDist.expect_bind,Channel.ofDet,ProbDist.expect_dirac]
  simp only [Channel.payoff,Channel.score,k]
  simp only [ProbDist.expect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [conditional,ite_mul]
  ring

theorem observe_weighted (u : X → A → ℝ) (d : S → A) :
    (h.observe s).payoff (Channel.weighted μ.p u) d =
      ν.p.expect (fun a => u (p a) (d (s a))) := by
  rw [h.observe_payoff]
  exact ν.p.expect_congr fun a => mul_div_cancel_left₀ _ (μ.pos _).ne'

open Classical in
theorem observe_map {T : Type} [Fintype T] (f : S → T) :
    (Channel.ofDet f).comp (h.observe s) = h.observe (f ∘ s) := by
  classical
  ext x t
  simp only [observe,← Channel.comp_assoc]
  have e : (Channel.ofDet (R := ℝ) f).comp (Channel.ofDet s) = Channel.ofDet (f ∘ s) := by
    ext i j
    simp only [Channel.comp_apply,Channel.ofDet_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Function.comp_apply]
  rw [e]

end Push

end Rati.Condensation.Law
