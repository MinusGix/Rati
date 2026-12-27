/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DecisionPosterior
import Rati.Condensation.AppendCode

/-!
# Posterior statistics as invariants of finite experiments

Average any function of a posterior. The statistic is well defined
even when the output alphabet has unused labels.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F S D T : Type} [Fintype E] [Fintype F] [Fintype S] [Fintype D] [Fintype T]
    {μ : Law E} {ν : Law F} {z : F → E}

/-- Realize an arbitrary finite channel with a prescribed input law. -/
theorem realize_channel (μ : Law E) (K : Channel E D ℝ) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (x : G → E) (t : G → D) (h : ρ.Push μ x),
      h.observe t = K := by
  classical
  obtain ⟨J,j,τ,d,w,_⟩ := μ.push_id.simulate_rule id K
  rw [TwoReader.Experiment.observe_state,Channel.comp_id] at w
  exact ⟨_,_,_,_,_,_,w⟩

def posteriorMean (μ : Law E) (K : Channel E S ℝ) (f : (E → ℝ) → ℝ) :=
  (K.marginal μ.p).expect fun s => f (fun e => μ.p e * K e s / K.marginal μ.p s)

theorem Push.marginal (h : ν.Push μ z) (s : F → S) (b : S) :
    (h.observe s).marginal μ.p b = ν.mass s b := by
  classical
  simp only [Channel.marginal_apply,h.observe_mass,Law.mass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases e : s a = b <;> simp [e]

theorem Push.posteriorMean (h : ν.Push μ z) (s : F → S) (f : (E → ℝ) → ℝ) :
    μ.posteriorMean (h.observe s) f = ν.p.expect (f ∘ ν.posterior z s ∘ s) := by
  simp only [Law.posteriorMean,ProbDist.expect,h.marginal,h.observe_mass]
  exact ν.group_on s Finset.univ (fun _ => Finset.mem_univ _) (f ∘ ν.posterior z s)

theorem posteriorMean_eq (μ : Law E) {K : Channel E S ℝ} {L : Channel E T ℝ}
    (a : K.decisions = L.decisions) (f : (E → ℝ) → ℝ) :
    μ.posteriorMean K f = μ.posteriorMean L f := by
  obtain ⟨_,_,_,_,s,h,rfl⟩ := μ.realize_channel K
  obtain ⟨_,_,_,_,t,g,rfl⟩ := μ.realize_channel L
  rw [h.posteriorMean,g.posteriorMean]
  exact (Push.posterior_law a).expect f

end Rati.Condensation.Law
