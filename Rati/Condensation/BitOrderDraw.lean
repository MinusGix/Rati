/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitBatches
import Rati.Condensation.BitGroupWeights
import Rati.Condensation.BitOrderValue
import Rati.Condensation.BitValues

/-!
# Isolating an arbitrary finite law at arbitrary fixed order
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Filter
variable {σ : Law Bool} {Q : ℤ[X]} {r n : ℕ} {D : Type} [Fintype D] {y : D → ℝ}

theorem group_order (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    {N : ℕ} (l : 0 < N) (r : ℕ) :
    ∃ a b : ℝ, let v : Fin N ⊕ Fin (N + 1) → ℝ := Sum.elim (fun _ => a) (fun _ => b)
               (∑ j, v j = 1) ∧ ∀ j, OrderValue Q (σ.p true) r (v j) := by
  obtain ⟨A,B,d,e,s,h⟩ := group_weights i z l r
  refine ⟨aeval (σ.p true) A,aeval (σ.p true) B,?_,?_⟩
  · have u := congrArg (aeval (σ.p true)) s
    simpa [Fintype.sum_sum_type] using u
  rintro (j|j)
  · exact ⟨A,rfl,d,fun _ t a k => (h t a k).1⟩
  exact ⟨B,rfl,e,fun _ t a k => (h t a k).2⟩

/-- Each weight is realized at order r on a separate input block.
The two groups can then choose a labeling for order r+1. -/
theorem order_draw (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q))
    (s : ∑ d, y d = 1) (h : ∀ d, OrderValue Q (σ.p true) r (y d)) :
    ∃ n : ℕ, ∃ f : (Fin n → Bool) → D, IsolatedRow σ y r f := by
  induction r generalizing D with
  | zero =>
    obtain ⟨n,f,c⟩ := (draw_values i z l b s (fun d => (h d).positive)).exists
    exact ⟨n,f,fun d => below_succ.mp (mean_zero (congrFun c d))⟩
  | succ r ih =>
    obtain ⟨P,e,a,t⟩ := lift_order i z l b s h
    obtain ⟨n,N,u,⟨f,w⟩,⟨g,j⟩⟩ := consecutive_batches e a t
    obtain ⟨x,y,c,v⟩ := group_order i z u r
    obtain ⟨m,k,q⟩ := ih c v
    have o := (w.scale x).combine (j.scale y)
    simp only [mul_one] at o
    exact ⟨n + m,_,o.select q⟩

theorem order_draw_eventually (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q))
    (s : ∑ d, y d = 1) (h : ∀ d, OrderValue Q (σ.p true) r (y d)) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → D, IsolatedRow σ y r f := by
  obtain ⟨m,g,c⟩ := order_draw i z l b s h
  refine (eventually_ge_atTop m).mono fun n a => ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  exact ⟨fun w => g (w ∘ firstBlock m k), fun d => below_succ.mp ((below_succ.mpr (c d)).pad k)⟩

omit [Fintype D] in
theorem row_order_value {f : (Fin n → Bool) → D}
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0) (a : IsolatedRow σ y r f) (d : D) :
    OrderValue Q (σ.p true) r (y d) := by
  classical
  let g := fun w => decide (f w = d)
  have c : Centered (fun _ => σ) r (fun w => (if g w then 1 else 0) - y d) := by
    simpa [g,hit] using a d
  have v := c.event_dvd (TwoReader.Experiment.bit_line (algebraMap ℤ ℝ) σ true)
  rw [Bool.not_true,weight_eq] at v
  have e : Flat.event weight g = massPoly g true := by simp [massPoly,Flat.event]
  rw [e] at v
  obtain ⟨u,t⟩ := (contact_iff (r := r) i z).mp v
  exact ⟨_,u,t,fun m x b _ => mass_inside m x b⟩

theorem order_draw_iff (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) (s : ∑ d, y d = 1) :
    (∃ n : ℕ, ∃ f : (Fin n → Bool) → D, IsolatedRow σ y r f) ↔
      ∀ d, OrderValue Q (σ.p true) r (y d) :=
  ⟨fun ⟨_,_,a⟩ => row_order_value i z a,order_draw i z l b s⟩

end Rati.Condensation.Law.BitPoly
