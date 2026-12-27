/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FlatExpansion

/-!
# The probability polynomial of a deterministic event
-/

noncomputable section
namespace Rati.Condensation.Law.Flat
open Rati.Learning Polynomial

variable {E R : Type} [Fintype E] [CommRing R] {n : ℕ}

open Classical in
/-- Pull the law back to a line through the point mass at a. -/
def line (a : E) (b : E → R) (e : E) : R[X] :=
  C (if e = a then 1 else 0) + C (b e) * X

def event (w : E → R[X]) (f : (Fin n → E) → Bool) : R[X] :=
  ∑ v, (if f v then ∏ i, w (v i) else 0)

theorem sum_line (a : E) {b : E → R} (s : ∑ e, b e = 0) : ∑ e, line a b e = 1 := by
  classical
  simp [line, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, s]

theorem sum_words {w : E → R[X]} (s : ∑ i, w i = 1) (n : ℕ) :
    (∑ v : Fin n → E, ∏ i, w (v i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => E) (fun _ x => w x)]
  simp [s]

theorem event_degree (a : E) (b : E → R) (f : (Fin n → E) → Bool) :
    (event (line a b) f).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro v _
  split
  · apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => (natDegree_add_le _ _).trans
        (max_le (by rw [natDegree_C]; decide) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
      _ = _ := by simp
  simp

theorem event_zero (a : E) (b : E → R) (f : (Fin n → E) → Bool) :
    eval 0 (event (line a b) f) = if f (fun _ => a) then 1 else 0 := by
  classical
  rw [event, eval_finsetSum, Finset.sum_eq_single (fun _ => a)]
  · split <;> simp [line]
  · intro w _ h
    obtain ⟨i, y⟩ := Function.ne_iff.mp h
    split
    · rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [line, y])
    simp
  simp

theorem map_event {S : Type} [CommRing S] (φ : R →+* S)
    (w : E → R[X]) (f : (Fin n → E) → Bool) :
    (event w f).map φ = event (fun x => (w x).map φ) f := by
  simp only [event, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split <;> simp [Polynomial.map_prod]

end Rati.Condensation.Law.Flat
