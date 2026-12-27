/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitLift
import Rati.Condensation.BitPartition
import Rati.Condensation.BlockPinning

/-!
# Finite draws from a bit with unit endpoints
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Filter Set TwoReader TwoReader.Experiment
variable {σ : Law Bool} {Q : ℤ[X]} {n : ℕ} {D : Type}

theorem mass_inside [DecidableEq D] {f : (Fin n → Bool) → D} {d : D}
    (h : massPoly f d ≠ 0) (x : ℝ) (v : x ∈ Ioo (0 : ℝ) 1) :
    0 < aeval x (massPoly f d) := by
  obtain ⟨w,rfl⟩ : ∃ w, f w = d := by
    by_contra! b
    exact h (by simp [massPoly,b])
  rw [show x = (toss x v).p true from rfl,mass_eval]
  exact ((toss x v).iid n).mass_pos f w

/-- Nonempty events have positive mass at every interior bias. -/
theorem mass_positive (σ : Law Bool) (Q : ℤ[X])
    (f : (Fin n → Bool) → D) (d : D) :
    PositiveValue Q (σ.p true) ((σ.iid n).mass f d) := by
  classical
  exact ⟨massPoly f d,mass_eval σ f d,fun h x v _ => mass_inside h x v⟩

variable [Fintype D]

theorem draw_values (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    {y : D → ℝ} (s : ∑ d, y d = 1) (h : ∀ d, PositiveValue Q (σ.p true) (y d)) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → D, (σ.iid n).mass f = y := by
  classical
  obtain ⟨P,v,b,t⟩ := lift_values i z l r s h
  refine (partition v b).mono fun n a => ?_
  obtain ⟨f,w⟩ := a
  exact ⟨f,funext fun d => by rw [← mass_eval,w,t]⟩

/-- One finite word suffices for a target law exactly when all its
probabilities are positive polynomial values at all interior conjugates.
The draw then exists at every sufficiently large length. -/
theorem finite_draw_iff (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    (κ : Law D) :
    (∃ n : ℕ, ∃ f : (Fin n → Bool) → D, (σ.iid n).Push κ f) ↔
      ∀ d, PositiveValue Q (σ.p true) (κ.p d) := by
  constructor
  · rintro ⟨_,f,h⟩ d
    rw [← h d]
    exact mass_positive σ Q f d
  intro h
  obtain ⟨n,f,v⟩ := (draw_values i z l r κ.p.sum_eq_one h).exists
  exact ⟨n,f,congrFun v⟩

end Rati.Condensation.Law.BitPoly
