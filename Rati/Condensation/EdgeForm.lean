/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.SlotPolynomials
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-!
# Two-variable integer tests along the edges

The cost of a test is charged once to each endpoint. The bound
is independent of the graph and of the number of slots.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {I : Type} {p : I → ℂ} {f g : I → I → ℂ} {t : ℕ}

def fee (u : Slot t × Slot t) (v : Slot t) : ℕ :=
  (if u.1 = v then 1 else 0) + (if u.2 = v then 1 else 0)

def PairForm (p : I → ℂ) (f : I → I → ℂ) :=
  ∃ L : ℕ, ∀ {t : ℕ} (u : Slot t × Slot t),
    Box p (fun v => L * fee u v) (fun x => f (x u.1) (x u.2))

namespace PairForm

theorem const (a : ℤ) : PairForm p (fun _ _ => (a:ℂ)) :=
  ⟨0,fun _ => Box.const a⟩

theorem one : PairForm p (fun _ _ => 1) := ⟨0,fun _ => Box.one⟩

theorem add (a : PairForm p f) (b : PairForm p g) : PairForm p (fun i j => f i j + g i j) := by
  obtain ⟨K,c⟩ := a
  obtain ⟨L,d⟩ := b
  exact ⟨K + L,fun u => ((c u).mono (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_right _ _))).add
    ((d u).mono (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

theorem mul (a : PairForm p f) (b : PairForm p g) : PairForm p (fun i j => f i j * g i j) := by
  obtain ⟨K,c⟩ := a
  obtain ⟨L,d⟩ := b
  refine ⟨K + L,fun u => ?_⟩
  simp only [Nat.add_mul]
  exact (c u).mul (d u)

theorem prod {A : Type} {s : Finset A} {F : A → I → I → ℂ}
    (h : ∀ j ∈ s, PairForm p (F j)) : PairForm p (fun a b => ∏ j ∈ s, F j a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact one
  | @insert i s a ih =>
    simp only [prod_insert a]
    exact (h i (mem_insert_self _ _)).mul (ih fun j u => h j (mem_insert_of_mem u))

theorem pow (a : PairForm p f) (n : ℕ) : PairForm p (fun i j => f i j ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul a

theorem slot (i : Slot t) : Box p (fun j => if i = j then 1 else 0)
    (fun x => p (x i)) := by
  let k := fun j => if i = j then 1 else 0
  have h : monomial p 1 k = fun x => p (x i) := by
    funext x
    simp only [monomial,Int.cast_one,one_mul]
    rw [prod_eq_single i]
    · simp [k]
    · intro b _ l
      simp [k,l.symm]
    · simp
  rw [← h]
  exact .term _ le_rfl

theorem left (p : I → ℂ) : PairForm p (fun i _ => p i) :=
  ⟨1,fun u => (slot u.1).mono fun v => by rw [one_mul]; exact Nat.le_add_right _ _⟩

theorem right (p : I → ℂ) : PairForm p (fun _ j => p j) :=
  ⟨1,fun u => (slot u.2).mono fun v => by rw [one_mul]; exact Nat.le_add_left _ _⟩

open Polynomial

theorem poly (a : PairForm p f) (H : ℤ[X]) :
    PairForm p (fun i j => aeval (f i j) H) := by
  induction H using Polynomial.induction_on' with
  | add y z u v => simp only [map_add]; exact u.add v
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq]
    exact (const c).mul (a.pow n)

end PairForm

end Rati.Condensation.Law.Marginal.Consensus
