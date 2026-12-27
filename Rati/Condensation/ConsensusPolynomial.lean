/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ComparisonPatterns
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A linear number of slots for robust evaluation of all small products

A single integral comparison with value one on the diagonal and
zero at every pair of unequal profiles suffices. Neither the degree
in a given slot nor the set of allowed slot powers grows with t.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {I D : Type} [Finite D] {p : I → ℂ} {q : I → D → ℂ}

structure Comparable (p : I → ℂ) (q : I → D → ℂ) : Prop where
  values : ∀ d, PairForm p (fun i _ => q i d)
  test : ∃ W : I → I → ℂ, PairForm p W ∧ (∀ i, W i i = 1) ∧
    ∀ i j, W i j ≠ 0 → q i = q j

theorem product_bound (a : ∀ d, PairForm p (fun i _ => q i d)) :
    ∃ K : ℕ, ∀ {t m : ℕ} (j : Fin m ↪ Slot t) (d : Fin m → D),
      Box p (fun _ => K) (fun x => ∏ l, q (x (j l)) (d l)) := by
  let := Fintype.ofFinite D
  choose L u using a
  let C := (univ : Finset D).sup L
  refine ⟨C * 2,fun {t m} j d => ?_⟩
  let B := fun (i : Fin m) (v : Slot t) => L (d i) * fee (j i,j i) v
  refine (Box.prod (B := B) (F := fun i x => q (x (j i)) (d i)) (s := univ)
    (fun i _ => u (d i) (j i,j i))).mono fun v => ?_
  change ∑ i, B i v ≤ C * 2
  by_cases h : ∃ i, j i = v
  · obtain ⟨i,rfl⟩ := h
    rw [sum_eq_single i]
    · simp only [B,fee,ite_true]
      exact Nat.mul_le_mul_right 2 (le_sup (f := L) (mem_univ _))
    · intro l _ e
      simp [B,fee,show j l ≠ j i from fun w => e (j.injective w)]
    · simp
  simp [B,fee,not_exists.mp h]

/-- All products of up to t entries have an integer representative
on 8t slots that tolerates arbitrary changes to t of the slots. -/
def Robust (p : I → ℂ) (q : I → D → ℂ) : Prop :=
  ∃ K : ℕ, ∀ {t m : ℕ}, 0 < t → m ≤ t → ∀ d : Fin m → D,
    ∃ F : (Slot t → I) → ℂ, Box p (fun _ => K) F ∧
      ∀ i x, Near x i → F x = ∏ j, q i (d j)

theorem Comparable.robust (a : Comparable p q) : Robust p q := by
  obtain ⟨W,w,h,g⟩ := a.test
  obtain ⟨K,c⟩ := pattern_bound w
  obtain ⟨L,l⟩ := product_bound a.values
  refine ⟨K + L,fun {t m} u v d => ?_⟩
  obtain ⟨e,b,y⟩ := bounded_edges u
  let j (s : Edges t) := (Fin.castLEEmb v).trans (pick s)
  let F (s : Edges t) (x : Slot t → I) := pattern W e s x * ∏ k, q (x (j s k)) (d k)
  refine ⟨fun x => ∑ s ∈ e.powerset, F s x, Box.sum (F := F)
    (fun s f => (c e y s f).mul (l (j s) d)), fun i x z => ?_⟩
  conv_rhs => rw [← one_mul (∏ k, q i (d k)),← total W e x,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  by_cases m : pattern W e s x = 0
  · simp [F,m]
  unfold F
  exact congrArg (_ * ·) (prod_congr rfl fun k _ =>
    congrFun (selected h g b z m (Fin.castLE v k)) (d k))

end Rati.Condensation.Law.Marginal.Consensus
