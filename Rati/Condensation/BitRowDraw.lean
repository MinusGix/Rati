/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitSlope
import Rati.Condensation.BitValues
import Rati.Condensation.BitRules
import Rati.Condensation.BitContact

/-!
# Isolating all labels of a stationary row
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Filter Set TwoReader TwoReader.Experiment
variable {σ : Law Bool} {Q : ℤ[X]} {n : ℕ} {D : Type} {y : ℝ}

/-- The event test forces the derivative condition on any row entry. -/
theorem event_flat_value (Q : ℤ[X]) (g : σ.IsolatedEvent n 1 y) :
    FlatValue Q (σ.p true) y := by
  obtain ⟨f,h⟩ := g
  have v := h.event_dvd (bit_line (algebraMap ℤ ℝ) σ true)
  rw [Bool.not_true,weight_eq] at v
  have e : Flat.event weight f = massPoly f true := by simp [massPoly,Flat.event]
  rw [e] at v
  have t := pow_sub_one_dvd_derivative_of_pow_dvd v
  rw [Nat.add_sub_cancel,pow_one,map_sub,derivative_C,sub_zero,derivative_map] at t
  refine ⟨massPoly f true,Contact.value (k := 2) v (by decide),?_,
    fun w x a _ => mass_inside w x a⟩
  rw [aeval_def,eval₂_eq_eval_map]
  exact dvd_iff_isRoot.mp t

theorem flat_row [Fintype D] (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    {q : D → ℝ} (s : ∑ d, q d = 1) (h : ∀ d, FlatValue Q (σ.p true) (q d)) :
    ∀ᶠ m : ℕ in atTop, ∃ f : (Fin m → Bool) → D,
      ∀ d, CountCentered σ (fun w => hit d (f w) - q d) := by
  classical
  choose H a b c using h
  have e : ∑ d, aeval (σ.p true) (H d) = 1 := by simp only [a,s]
  obtain ⟨P,v,u,t,y⟩ := interpolate i z l r e c
  refine (partition v u).mono fun m w => ?_
  obtain ⟨f,k⟩ := w
  exact ⟨f,fun d => BitPoly.row_centered (by rw [k,t,a]) (by rw [k,y b])⟩

/-- A whole finite family of stationary rows can be isolated at
one common length. Its entries may include zero probabilities. -/
theorem flat_rows {I : Type} [Finite I] [Fintype D]
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    {q : I → D → ℝ} (s : ∀ a, ∑ d, q a d = 1) (h : ∀ a d, FlatValue Q (σ.p true) (q a d)) :
    ∃ m : ℕ, ∀ a, ∃ f : (Fin m → Bool) → D, IsolatedRow σ (q a) 1 f := by
  obtain ⟨m,t⟩ := (eventually_all.mpr fun a => flat_row i z l r (s a) (h a)).exists
  obtain ⟨n,f,g,u,v⟩ := selectors l r
  refine ⟨m * n + Fintype.card (Fin 3) ^ m,fun a => ?_⟩
  obtain ⟨b,c⟩ := t a
  obtain ⟨y,j⟩ := isolate_row u (Nat.lt_two_pow_self.le : m ≤ 2 ^ m) b
  exact ⟨y,j _ _ (v σ z) c⟩

end Rati.Condensation.Law.BitPoly
