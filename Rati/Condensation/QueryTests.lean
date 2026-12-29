/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.QueryObservation
import Rati.Learning.SimulationTests

/-!
# Scoring a randomized reader of a file and a query

The test sees only the state selected by the query and the
simulated signal. Its expectation is linear in the input law.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

open ProbDist

variable {E F X I S D : Type} [Fintype E] [Fintype F] [Fintype X]
    [Fintype I] [Fintype S] [Fintype D] {μ : Law X} {ν : Law F}
    {θ : Law E} {τ : Law I} {p : F → E} {z : X × I → E}

theorem Push.decoded_expect (a : ν.Push θ p) (s : F → S) (R : Channel S D ℝ)
    (l : E → D → ℝ) :
    ν.p.expect (fun w => (R (s w)).expect (l (p w))) =
      θ.p.expect (fun e => (R.comp (a.observe s) e).expect (l e)) := by
  refine (a.observe_weighted s (fun e y => (R y).expect (l e)) id).symm.trans ?_
  simp only [Channel.payoff,Channel.score,Channel.weighted,ProbDist.expect,Channel.comp_apply,
    id_eq,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [Fintype E] [Fintype X] [Fintype S] in
def queryLoss (τ : Law I) (z : X × I → E) (s : X → S) (R : Channel (S × I) D ℝ)
    (l : E → D → ℝ) (w : X) :=
  τ.p.expect (fun i => (R (s w,i)).expect (l (z (w,i))))

theorem query_expect (a : (μ.prod τ).Push θ z) (s : X → S)
    (R : Channel (S × I) D ℝ) (l : E → D → ℝ) :
    μ.p.expect (queryLoss τ z s R l) =
      θ.p.expect (fun e => (R.comp (μ.push_id.queried a s) e).expect (l e)) := by
  exact (prod_expect μ τ (fun w => (R (s w.1,w.2)).expect (l (z w)))).symm.trans
    (a.decoded_expect (fun w => (s w.1,w.2)) R l)

theorem query_iff (a : (μ.prod τ).Push θ z) (s : X → S)
    (R : Channel (S × I) D ℝ) (K : Channel E D ℝ) (t : ℝ) :
    (∀ l, K.SafeTest t l → μ.p.expect (queryLoss τ z s R l) ≤ 0) ↔
      ∀ e, tvDist (K e) (R.comp (μ.push_id.queried a s) e) ≤ t := by
  simp_rw [query_expect a]
  exact Channel.safeTests_iff θ.p θ.pos

end Rati.Condensation.Law
