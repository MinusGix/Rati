/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.JointSubword
import Rati.Condensation.ExperimentPrice
import Rati.Condensation.SimulatedSignal

/-!
# An arbitrary random readout of a mixture

Move the independent seed into the fine label. The price and the
state law of each posterior are unchanged.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F]
    {w : Law F} {P : F → Law E} {μ : Law E}
    {T : Type} [Fintype T]

open TwoReader.Experiment

theorem Mixture.withSeed (a : Mixture w P μ) (τ : Law T) :
    Mixture (w.prod τ) (P ∘ Prod.fst) μ :=
  fun x => ((w.prod_fst τ).expect (fun i => (P i).p x)).trans (a x)

theorem seed_law (w : Law F) (P : F → Law E) (τ : Law T) :
    ((w.prod τ).compound (P ∘ Prod.fst)).SameLaw (fun z => (z.2,z.1))
      ((w.compound P).prod τ) (fun z => (z.1.2,z.1.1,z.2)) := by
  apply SameLaw.of_expect
  intro g
  simp only [Function.comp_apply,ProbDist.expect,Fintype.sum_prod_type,
    prod_apply,Fintype.sum_sigma,compound,mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

variable [Fintype D] {X : Type} {I B C : ℝ}

theorem Regular.readout (p : Regular w P μ I B C)
    (x : Bool → E → X) (G : Channel F D ℝ) :
    ∃ (T : Type) (_ : Fintype T) (τ : Law T) (t : F × T → D)
      (u : Regular (w.prod τ) (P ∘ Prod.fst) μ I B C),
      u.mean.push.observe (t ∘ Sigma.fst) = G.comp (p.mean.push.observe Sigma.fst) ∧
      price x u.mean.push Sigma.fst = price x p.mean.push Sigma.fst := by
  obtain ⟨J,j,τ,t,e,m⟩ := p.mean.push.simulate_rule Sigma.fst G
  have s := seed_law w P τ
  have u : Regular (w.prod τ) (P ∘ Prod.fst) μ I B C :=
    ⟨p.mean.withSeed τ,fun i => p.info i.1,p.size,fun i => p.lower i.1,fun i => p.bound i.1⟩
  refine ⟨J,j,τ,t,u,?_,?_⟩
  · exact (SameLaw.observe (s.map (Prod.map id t)) u.mean.push
      (((w.compound P).prod_fst τ).comp p.mean.push)).trans e
  have f {A : Type} (g : E → A) :
      ((w.prod τ).compound (P ∘ Prod.fst)).given (g ∘ Sigma.snd) Sigma.fst =
        (w.compound P).given (g ∘ Sigma.snd) Sigma.fst :=
    (SameLaw.given (s.map (Prod.map g id))).trans (m (g ∘ Sigma.snd))
  have a : ((w.prod τ).compound (P ∘ Prod.fst)).given Sigma.snd Sigma.fst =
      (w.compound P).given Sigma.snd Sigma.fst := f id
  rw [price_rates,price_rates]
  simp only [a,f]

end Rati.Condensation.Law.Marginal
