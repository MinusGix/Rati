/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FractionArithmetic
import Rati.Condensation.BlockPinning

/-!
# The repeatable probabilities of a finite source

A single real number must pass the sign test at both ends of
the unit interval. This characterizes its use at any order,
including as one coordinate in a larger alphabet.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {q : ℝ}

theorem event_toss (h : q ∈ Ioo (0 : ℝ) 1) {n r : ℕ} :
    σ.IsolatedEvent n r q ↔ ∃ f : (Fin n → E) → Bool, IsolatedDraw σ (toss q h) r f := by
  refine ⟨?_,fun ⟨_,a⟩ => row_event a true⟩
  rintro ⟨f,b⟩
  refine ⟨f,?_⟩
  have e (c : Bool) : hit true c = if c then 1 else 0 := by cases c <;> simp [hit]
  have a (c : Bool) : hit false c - (toss q h).p false =
      0 - ((if c then 1 else 0) - q) := by
    cases c <;> simp [hit,toss]
  intro d
  cases d
  · simp only [a]
    exact below_succ.mp (OrthogonalBelow.zero.sub (below_succ.mpr b))
  · simp only [e]
    exact b

theorem recurring_tag_iff (h : q ∈ Ioo (0 : ℝ) 1) :
    Recurring σ q ↔ FreeFraction (ExactCode σ (fun _ => id) (withTag σ id (toss q h))) := by
  rw [finite_fraction_iff,tag_isolated_iff]
  exact forall_congr' fun _ => exists_congr fun _ => event_toss h

theorem recurring_iff (h : q ∈ Ioo (0 : ℝ) 1) :
    Recurring σ q ↔ Mixed σ ∧ q ∈ sourceField σ ∧ Positive σ q ∧ Positive σ (1-q) := by
  rw [recurring_tag_iff h,finite_tag_arithmetic_iff]
  refine and_congr_right fun _ => ⟨fun a => ⟨(a true).1,(a true).2,(a false).2⟩,?_⟩
  rintro ⟨f,x,y⟩ (_|_)
  · exact ⟨sub_mem (one_mem _) f,y⟩
  exact ⟨f,x⟩

end Rati.Condensation.TwoReader.Experiment
