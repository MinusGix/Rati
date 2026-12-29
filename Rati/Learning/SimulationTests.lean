/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EventTask

/-!
# A linear test for worst-state simulation error

A loss is allowed if its mean is nonpositive on every permitted
output law in each state. It suffices to check these losses in
expectation under one full-support prior. This formulation still
makes sense for subexperiments in which some states never occur.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set ProbDist

variable {E D : Type} [Fintype D] {K L : Channel E D ℝ} {t : ℝ}

def SafeTest (K : Channel E D ℝ) (t : ℝ) (l : E → D → ℝ) :=
  ∀ e (P : ProbDist D ℝ), tvDist (K e) P ≤ t → P.expect (l e) ≤ 0

theorem safeTests_iff [Fintype E] (μ : ProbDist E ℝ) (pos : ∀ e, 0 < μ e) :
    (∀ l, K.SafeTest t l → μ.expect (fun e => (L e).expect (l e)) ≤ 0) ↔
      ∀ e, tvDist (K e) (L e) ≤ t := by
  classical
  constructor
  · intro h e
    obtain ⟨s,a⟩ := event_gap K L e
    let r := K.eventValue (e,s) - t
    let f (d) := r - (if d ∈ s then 1 else 0 : ℝ)
    let l (x : E) := if x = e then f else fun _ => 0
    have v (P : ProbDist D ℝ) : P.expect f = r - ∑ d ∈ s, P d := by
      unfold f
      rw [expect_sub,expect_const]
      simp [expect,mul_ite]
    have ok : K.SafeTest t l := by
      intro x P b
      by_cases y : x = e
      · subst x
        simp only [l,ite_true,v]
        have g : K.eventValue (e,s) - ∑ d ∈ s, P d ≤ t :=
          (event_sub_le_tvDist _ _ _).trans b
        unfold r
        linarith only [g]
      simp [l,y,expect_const]
    have b := h l ok
    rw [expect,Finset.sum_eq_single e] at b
    · simp only [l,ite_true,v] at b
      have u := nonpos_of_mul_nonpos_right b (pos e)
      rw [← a]
      change K.eventValue (e,s) - t - L.eventValue (e,s) ≤ 0 at u
      linarith only [u]
    · intro y _ ne
      simp [l,ne,expect_const]
    simp
  intro b l ok
  exact (μ.expect_mono (fun e => ok e (L e) (b e))).trans_eq (μ.expect_const 0)

end Rati.Learning.Channel
