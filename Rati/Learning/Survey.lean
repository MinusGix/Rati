/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PanelCommunication
import Rati.Learning.IndependentProduct

/-!
# A finite list of questions with a shared answer alphabet

Each person is assigned a question in advance, answers from their
own history, and sends one label. The decoder sees the labelled
answers in order. Several people may receive the same question.
-/

noncomputable section
namespace Rati.Learning.Panel
open Filter Set Classification
open scoped Topology

structure Survey (Y D Q A : Type*) (N : ℕ) where
  ask : Q → Y → A
  assign : Fin N → Q
  decode : (Fin N → A) → D

namespace Survey

variable {Y D Q A : Type*} {N B : ℕ}

instance [Nonempty D] [Nonempty Q] [Nonempty A] : Nonempty (Survey Y D Q A N) :=
  ⟨⟨fun _ _ => Classical.arbitrary A, fun _ => Classical.arbitrary Q,
    fun _ => Classical.arbitrary D⟩⟩

def answers (s : Survey Y D Q A N) (w : Fin N → Y) (j : Fin N) := s.ask (s.assign j) (w j)

def result (s : Survey Y D Q A N) (w : Fin N → Y) := s.decode (s.answers w)

/-- Only one question is needed if each person can send a sufficient
local statistic. -/
theorem one_question [Nonempty Q] (r : Y → A) (d : (Fin N → A) → D) :
    ∃ s : Survey Y D Q A N, ∀ w, s.result w = d (r ∘ w) :=
  ⟨⟨fun _ => r, fun _ => Classical.arbitrary Q, d⟩, fun _ => rfl⟩

/-- Conversely an assignment of individual bits on any subpanel can
be implemented whenever there are enough questions. -/
theorem many_questions [Fintype Q] [Fintype A] [Nonempty Q] (hq : B ≤ Fintype.card Q)
    (ha : 2 ≤ Fintype.card A) (g : Fin B ↪ Fin N) (r : Fin B → Y → Bool)
    (d : (Fin B → Bool) → D) :
    ∃ s : Survey Y D Q A N, ∀ w, s.result w = d (fun j => r j (w (g j))) := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin B) ≤ Fintype.card Q by simpa using hq)
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool ≤ Fintype.card A by simpa using ha)
  let q := Function.extend g u (fun _ => Classical.arbitrary Q)
  let t := Function.extend u r (fun _ _ => false)
  refine ⟨⟨fun a y => v (t a y), q, fun a => d fun j => Function.invFun v (a (g j))⟩, ?_⟩
  intro w
  simp only [result, answers, q, t, g.injective.extend_apply, u.injective.extend_apply,
    Function.leftInverse_invFun v.injective _]

/-- Different deterministic questions preserve independence of answers
to people drawn independently. -/
theorem answers_law [Fintype Y] [Fintype A] [DecidableEq A] (p : ProbDist Y ℝ)
    (s : Survey Y D Q A N) :
    (p.iid N).map s.answers = ProbDist.pi (fun i => p.map (s.ask (s.assign i))) := by
  classical
  ext a
  let f (i : Fin N) (y : Y) := if s.ask (s.assign i) y = a i then (1 : ℝ) else 0
  have h (w : Fin N → Y) : ∏ i, f i (w i) = if s.answers w = a then 1 else 0 := by
    split
    · next e => exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun e i)
    next e =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp e
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have e := p.iid_factor N f
  simp_rw [h] at e
  rw [ProbDist.map_apply, ProbDist.pi_apply]
  simpa only [ProbDist.expect, f, ProbDist.map_apply, mul_ite, mul_one, mul_zero] using e

end Survey

end Rati.Learning.Panel
