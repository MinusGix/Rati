/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ConsensusSlots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Integer polynomials with a separate degree budget at each slot

Only values on a finite alphabet of possible roots will matter.
Keeping the budget by slot allows all edge tests incident to a
vertex to use a single block of bounded length.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {I V J : Type} [Fintype V] {p : I → ℂ} {b c : V → ℕ} {f g : (V → I) → ℂ}

def monomial (p : I → ℂ) (a : ℤ) (k : V → ℕ) (x : V → I) : ℂ := a * ∏ i, p (x i) ^ k i

inductive Box (p : I → ℂ) (b : V → ℕ) : ((V → I) → ℂ) → Prop
  | term (a : ℤ) {k : V → ℕ} (h : k ≤ b) : Box p b (monomial p a k)
  | add {f g : (V → I) → ℂ} (a : Box p b f) (c : Box p b g) : Box p b (fun x => f x + g x)

namespace Box

theorem mono (h : Box p b f) (l : b ≤ c) : Box p c f := by
  induction h with
  | term a e => exact .term a (e.trans l)
  | add _ _ u v => exact .add u v

theorem const (a : ℤ) : Box p b (fun _ => (a:ℂ)) := by
  have h := Box.term (p := p) (b := b) a (k := fun _ => 0) (fun _ => Nat.zero_le _)
  rwa [show monomial p a (fun _ : V => 0) = (fun _ => (a:ℂ)) by
    funext; simp [monomial]] at h

theorem zero : Box p b (fun _ => 0) := by simpa using const (p := p) (b := b) 0

theorem one : Box p b (fun _ => 1) := by simpa using const (p := p) (b := b) 1

theorem mul (h : Box p b f) (v : Box p c g) :
    Box p (fun i => b i + c i) (fun x => f x * g x) := by
  induction h with
  | @term a k e =>
    induction v with
    | @term y l t =>
      have r (x : V → I) :
          monomial p a k x * monomial p y l x = monomial p (a*y) (fun i => k i + l i) x := by
        simp only [monomial,pow_add,Int.cast_mul,Finset.prod_mul_distrib]
        ring
      simp_rw [r]
      exact .term _ (fun j => Nat.add_le_add (e j) (t j))
    | add _ _ u v => simp_rw [mul_add]; exact .add u v
  | add _ _ u v => simp_rw [add_mul]; exact .add u v

theorem sub (h : Box p b f) (v : Box p b g) : Box p b (fun x => f x - g x) := by
  have o := (const (p := p) (b := fun _ : V => 0) (-1)).mul v
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,zero_add] at o
  simpa only [sub_eq_add_neg] using h.add o

theorem sum {s : Finset J} {F : J → (V → I) → ℂ}
    (h : ∀ j ∈ s, Box p b (F j)) : Box p b (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero (p := p) (b := b)
  | @insert i s l ih =>
    simp only [sum_insert l]
    exact (h i (mem_insert_self _ _)).add (ih fun j u => h j (mem_insert_of_mem u))

theorem prod {s : Finset J} {F : J → (V → I) → ℂ} {B : J → V → ℕ}
    (h : ∀ j ∈ s, Box p (B j) (F j)) :
    Box p (fun i => ∑ j ∈ s, B j i) (fun x => ∏ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact one
  | @insert i s l ih =>
    simp only [prod_insert l,sum_insert l]
    exact (h i (mem_insert_self _ _)).mul (ih fun j u => h j (mem_insert_of_mem u))

end Box

end Rati.Condensation.Law.Marginal.Consensus
