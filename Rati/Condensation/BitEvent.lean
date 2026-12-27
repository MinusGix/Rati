/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitNecessary
import Rati.Condensation.BitDegree

/-!
# The integer obstruction for the law of a shared bit
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

variable {n : ℕ} {σ : Law Bool}

def weight (b : Bool) : ℤ[X] := if b then X else 1 - X

theorem weight_eq :
    Flat.line false (fun w => if w = true then (1:ℤ) else -1) = weight := by
  funext b
  cases b <;> simp [Flat.line, weight, sub_eq_add_neg]

theorem weight_prob (σ : Law Bool) (b : Bool) :
    aeval (σ.p true) (weight b) = σ.p b := by
  have h := σ.p.sum_eq_one
  rw [Fintype.sum_bool] at h
  cases b
  · simp only [weight, Bool.false_eq_true, ite_false, map_sub, map_one, aeval_X]
    linarith only [h]
  simp [weight]

theorem event_end (f : (Fin n → Bool) → Bool) (b : Bool) :
    eval (if b then 1 else 0) (Flat.event weight f) = if f (fun _ => b) then 1 else 0 := by
  rw [Flat.event, eval_finsetSum, Finset.sum_eq_single (fun _ => b)]
  · by_cases t : f (fun _ => b) = true <;> cases b <;> simp_all [weight]
  · intro w _ h
    obtain ⟨i, y⟩ := Function.ne_iff.mp h
    by_cases e : f w = true
    · simp only [e, ite_true, eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change w i ≠ b at y
      cases b <;> cases k : w i <;> simp [weight, k] at y ⊢
    simp [e]
  simp

/-- A free pair supplies a fixed point of an integer probability
polynomial whose first derivative vanishes there. -/
theorem fixed_event {f : (Fin n → Bool) → Bool}
    (g : Centered (fun _ => σ) 1 (fun w => (if f w then 1 else 0) - σ.p true)) :
    aeval (σ.p true) (Flat.event weight f) = σ.p true ∧
      aeval (σ.p true) (derivative (Flat.event weight f)) = 0 := by
  have a := g.event_dvd (TwoReader.Experiment.bit_line (algebraMap ℤ ℝ) σ true)
  rw [Bool.not_true, weight_eq] at a
  have b := pow_sub_one_dvd_derivative_of_pow_dvd a
  rw [Nat.add_sub_cancel, pow_one, map_sub, derivative_C, sub_zero, derivative_map] at b
  have l := dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 1 + 1 ≠ 0)).trans a)
  rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at l
  constructor
  · rwa [aeval_def,eval₂_eq_eval_map]
  rw [aeval_def,eval₂_eq_eval_map]
  exact dvd_iff_isRoot.mp b

theorem endpoints (f : (Fin n → Bool) → Bool) :
    let F := Flat.event weight f
    (eval 0 F = 0 ∨ eval 0 F = 1) ∧ (eval 1 F = 0 ∨ eval 1 F = 1) := by
  dsimp only
  constructor
  · have t := event_end f false
    simp only [Bool.false_eq_true, ite_false] at t
    rw [t]
    split <;> simp
  have t := event_end f true
  simp only [ite_true] at t
  rw [t]
  split <;> simp

theorem flat_event (u : σ.IsolatedEvent n 1 (σ.p true)) :
    ∃ F : ℤ[X], aeval (σ.p true) F = σ.p true ∧
      aeval (σ.p true) (derivative F) = 0 ∧
      (eval 0 F = 0 ∨ eval 0 F = 1) ∧ (eval 1 F = 0 ∨ eval 1 F = 1) := by
  obtain ⟨f,g⟩ := u
  have a := fixed_event g
  exact ⟨Flat.event weight f,a.1,a.2,endpoints f⟩

theorem necessary (u : σ.IsolatedEvent n 1 (σ.p true)) {Q : ℤ[X]}
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0) : Passes Q := by
  obtain ⟨_,a,b,x,y⟩ := flat_event u
  have e := TwoReader.Experiment.bit_inside σ true
  exact passes_of_flat i z e.1 e.2 a b x y

theorem witness (u : σ.IsolatedEvent n 1 (σ.p true)) :
    ∃ Q : ℤ[X], Irreducible Q ∧ aeval (σ.p true) Q = 0 ∧ Passes Q := by
  obtain ⟨F,a,b,-⟩ := flat_event u
  have h : IsAlgebraic ℤ (σ.p true) := by
    refine ⟨X - F, fun v => ?_, by rw [map_sub, aeval_X, a, sub_self]⟩
    rw [← sub_eq_zero.mp v, derivative_X, map_one] at b
    exact one_ne_zero b
  obtain ⟨Q,i,z⟩ := irreducible_root h
  exact ⟨Q,i,z,necessary u i z⟩

end Rati.Condensation.Law.BitPoly
