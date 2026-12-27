/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.EdgeForm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Interpreting polynomial comparisons on a sparse graph

Each subset of edges records one possible set of successes. The
weights can be signed or complex. They sum to one, and every term
of nonzero weight reads out the desired values on a near-constant
assignment.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {I D : Type} {t : ℕ} {p : I → ℂ}
    {W : I → I → ℂ} {q : I → D → ℂ} {e s : Edges t}

def edge (W : I → I → ℂ) (u : Slot t × Slot t) (x : Slot t → I) :=
  W (x u.1) (x u.2)

def pattern (W : I → I → ℂ) (e s : Edges t) (x : Slot t → I) :=
  (∏ u ∈ s, edge W u x) * ∏ u ∈ e \ s, (1 - edge W u x)

theorem total (W : I → I → ℂ) (e : Edges t) (x : Slot t → I) :
    ∑ s ∈ e.powerset, pattern W e s x = 1 := by
  unfold pattern
  rw [← Finset.prod_add (fun u => edge W u x) (fun u => 1 - edge W u x)]
  simp

theorem selected (h : ∀ a, W a a = 1) (g : ∀ a b, W a b ≠ 0 → q a = q b)
    (d : Hits e (2 * t)) {i : I} {x : Slot t → I} (v : Near x i)
    (a : pattern W e s x ≠ 0) (j : Fin t) :
    q (x (pick s j)) = q i := by
  have w := left_ne_zero_of_mul a
  have l := right_ne_zero_of_mul a
  refine pick_eq d v _ ?_ ?_ j
  · intro u m r
    by_contra k
    apply prod_ne_zero_iff.mp l u (mem_sdiff.mpr ⟨m,k⟩)
    rw [edge,r,h,sub_self]
  exact fun u m => g _ _ (prod_ne_zero_iff.mp w u m)

theorem pattern_bound (w : PairForm p W) :
    ∃ K : ℕ, ∀ {t : ℕ} (e : Edges t), (∀ v, degree e v ≤ 2048) →
      ∀ s ∈ e.powerset, Box p (fun _ => K) (pattern W e s) := by
  obtain ⟨L,u⟩ := w
  refine ⟨L * 2048 + L * 2048,fun {t} e d s h => ?_⟩
  have b (A : Edges t) (z : A ⊆ e) (v : Slot t) :
      ∑ j ∈ A, L * fee j v ≤ L * 2048 := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset z).trans (d v))
  have c : Box p (fun _ => L * 2048) (fun x => ∏ j ∈ s, edge W j x) :=
    (Box.prod (B := fun j v => L * fee j v) (F := edge W) (s := s)
      fun j _ => u j).mono (b s (mem_powerset.mp h))
  have f : Box p (fun _ => L * 2048) (fun x => ∏ j ∈ e \ s, (1 - edge W j x)) :=
    (Box.prod (B := fun j v => L * fee j v) (F := fun j x => 1 - edge W j x) (s := e \ s)
      fun j _ => Box.one.sub (u j)).mono (b _ sdiff_subset)
  exact c.mul f

end Rati.Condensation.Law.Marginal.Consensus
