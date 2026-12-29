/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DeterministicDecision

/-!
# A deterministic cover with several expected loss constraints

Record the vector of loss values during the covering step.
Discharge the remaining randomization using a common best
decision for each input. No approximation of the loss bounds
or restriction on the input law is needed.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X B J T : Type} [Fintype E] [Fintype X] [Fintype B] [Fintype J]
    [Fintype T] {μ : Law X} {ν : Law E} {x : E → X}

/-- The decision table has no random seed. The comparison
distribution on decisions can be arbitrary. -/
theorem Push.decision_cover_map {D : Type} [Finite D] (p : ν.Push μ x) (s : E → B)
    (read : B → D) (z : X → D → T) (d : J → T → ℝ) (best : X → D)
    (h : ∀ i a b, d i (z a (best a)) ≤ d i (z a b)) :
    ∃ f : X → D,
      μ.H f ≤ ν.H s - ν.given s x + log (Fintype.card T) +
        Cover.overhead (Fintype.card B) + log (Fintype.card J + 1 : ℝ) ∧
      ∀ i, μ.p.expect (fun a => d i (z a (f a))) ≤
        ν.p.expect (fun w => d i (z (x w) (read (s w)))) := by
  let l w := z (x w) (read (s w))
  let g w := (x w,l w)
  obtain ⟨e,ok,price⟩ := Cover.reassign ν g s
  obtain ⟨f,cost,loss⟩ :=
    p.deterministic_decision (read ∘ s ∘ e) (fun i a b => d i (z a b)) best h
  have lowCost : ν.H (read ∘ s ∘ e) ≤ ν.H (s ∘ e) := ν.H_mono (fun _ _ a => congrArg read a)
  have price' := lowCost.trans price
  refine ⟨f,cost.trans (add_le_add_left (price'.trans ?_) _),fun i => (loss i).trans_eq ?_⟩
  · have up : ν.H g ≤ ν.H x + log (Fintype.card T) :=
      (ν.H_pair_le x l).trans (add_le_add le_rfl (ν.H_card _))
    have low : ν.given x s ≤ ν.given g s := by
      rw [Law.given,Law.given]
      refine sub_le_sub ?_ le_rfl
      exact ν.H_mono (fun _ _ h => congrArg (fun p => (p.1.1,p.2)) h)
    linarith only [up,low,ν.given_swap g s,ν.given_swap x s]
  apply ProbDist.expect_congr
  intro w
  have eq : z (x w) (read (s (e w))) = z (x w) (read (s w)) := by
    have a : x (e w) = x w := congrArg Prod.fst (ok w)
    have b : z (x (e w)) (read (s (e w))) = z (x w) (read (s w)) := congrArg Prod.snd (ok w)
    rwa [a] at b
  exact congrArg (d i) eq

theorem Push.decision_cover (p : ν.Push μ x) (s : E → B)
    (z : X → B → T) (d : J → T → ℝ) (best : X → B)
    (h : ∀ i a b, d i (z a (best a)) ≤ d i (z a b)) :
    ∃ f : X → B,
      μ.H f ≤ ν.H s - ν.given s x + log (Fintype.card T) +
        Cover.overhead (Fintype.card B) + log (Fintype.card J + 1 : ℝ) ∧
      ∀ i, μ.p.expect (fun a => d i (z a (f a))) ≤
        ν.p.expect (fun w => d i (z (x w) (s w))) :=
  p.decision_cover_map s id z d best h

end Rati.Condensation.Law
