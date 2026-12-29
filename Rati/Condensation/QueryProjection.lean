/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ConditionalTransport
import Rati.Condensation.QueryTests
import Rati.Condensation.RepeatedStates
import Rati.Learning.CountReplacement

/-!
# An independent sample with hidden refinements

The reader uses only projected letters. A test involving a
hidden letter can be averaged against the conditional law of
that one letter, even after conditioning on the whole visible word.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

open ProbDist CountSimulation TwoReader.Experiment

variable {E F S D : Type} [Fintype E] [Fintype F] [Fintype D]
    {n : ℕ} [NeZero n] {ν : Law F} {μ : Law E} {p : F → E}
    {K : Channel E D ℝ} {t : ℝ}

def Push.projectTest (h : ν.Push μ p) (l : F → D → ℝ) (e : E) (d : D) :=
  (h.conditional e).expect (fun b => l b d)

theorem Push.safe_projection (h : ν.Push μ p) {l : F → D → ℝ}
    (a : (onStates K p).SafeTest t l) : K.SafeTest t (h.projectTest l) := by
  classical
  intro e P b
  unfold projectTest
  rw [expect_swap P (h.conditional e) (fun d i => l i d)]
  refine le_trans ?_ ((h.conditional e).expect_const 0).le
  apply Finset.sum_le_sum
  intro i _
  by_cases eq : p i = e
  · apply mul_le_mul_of_nonneg_left _ ((h.conditional e).nonneg i)
    apply a i P
    rwa [show onStates K p i = K e from congrArg K.kernel eq]
  simp [conditional,eq]

theorem Push.project_query (h : ν.Push μ p) (s : (Fin n → E) → S)
    (R : Channel (S × Fin n) D ℝ) (l : F → D → ℝ) :
    (ν.iid n).p.expect (queryLoss (position n) (uncurry id) (s ∘ word n p) R l) =
      (μ.iid n).p.expect (queryLoss (position n) (uncurry id) s R (h.projectTest l)) := by
  classical
  rw [← (h.iid n).conditional_mean]
  apply expect_congr
  intro w
  let P := (h.iid n).conditional w
  unfold queryLoss
  rw [expect_swap]
  apply expect_congr
  intro i
  let g (b : F) := (R (s w,i)).expect (l b)
  have avg : P.expect (fun v => g (v i)) = (h.conditional (w i)).expect g := by
    unfold P
    rw [h.conditional_word]
    exact expect_pi_eval (Y := fun _ : Fin n => F) (fun j => h.conditional (w j)) i g
  refine Eq.trans ?_ (avg.trans (expect_swap (h.conditional (w i)) (R (s w,i)) l))
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases e : word n p v = w
  · simp only [comp_apply,e,g,uncurry_apply_pair,id_eq,P]
  simp [P,conditional,e]

end Rati.Condensation.Law
