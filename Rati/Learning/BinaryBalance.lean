/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BinaryFeedback

/-!
# Allocate unreliable reports to a finite list of questions

Give the next person a question with the least accumulated strength.
No question finishes more than one unit behind any other.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

variable {Y I : Type*} [Fintype Y] [DecidableEq I] {N : ℕ}

def load (K : Fin N → Channel Bool Y ℝ) (q : Fin N → I) (a : I) :=
  ∑ j, if q j = a then strength (K j) else 0

theorem sum_load [Fintype I] (K : Fin N → Channel Bool Y ℝ) (q : Fin N → I) :
    ∑ a, load K q a = total K := by
  unfold load total
  rw [Finset.sum_comm]
  simp

theorem load_cons (K : Fin (N + 1) → Channel Bool Y ℝ)
    (q : Fin N → I) (a b : I) :
    load K (Fin.cons a q) b = (if a = b then strength (K 0) else 0) +
      load (fun j : Fin N => K j.succ) q b := by
  unfold load
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

variable [Nonempty I]

theorem balance [Finite I] (K : Fin N → Channel Bool Y ℝ) :
    ∃ q : Fin N → I, ∀ a b, load K q a ≤ load K q b + 1 := by
  let _ := Fintype.ofFinite I
  induction N with
  | zero =>
    refine ⟨Fin.elim0, fun a b => ?_⟩
    simp [load]
  | succ n ih =>
    let L (i : Fin n) := K i.succ
    obtain ⟨q, h⟩ := ih L
    obtain ⟨c, _, hc⟩ := Finset.exists_min_image Finset.univ (load L q) Finset.univ_nonempty
    refine ⟨Fin.cons c q, fun a b => ?_⟩
    rw [load_cons, load_cons]
    have ha := hc b (Finset.mem_univ _)
    have hb := h a b
    have hu := strength_mem (K 0)
    change _ + load L q a ≤ _ + load L q b + 1
    by_cases e : c = a
    · subst a
      rw [ite_eq_left rfl]
      split_ifs <;> linarith [hu.2]
    rw [ite_eq_right e]
    split_ifs <;> linarith [hu.1]

theorem allocate [Fintype I] (K : Fin N → Channel Bool Y ℝ) {r : ℝ}
    (h : Fintype.card I * (r + 1) ≤ total K) :
    ∃ q : Fin N → I, ∀ a, r ≤ load K q a := by
  obtain ⟨q, u⟩ := balance (I := I) K
  refine ⟨q, fun a => ?_⟩
  have c : (Fintype.card I : ℝ) * (r + 1) ≤ Fintype.card I * (load K q a + 1) := by
    apply h.trans
    rw [← sum_load K q]
    simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun b _ => u b a)
  have hc : (0 : ℝ) < Fintype.card I := by positivity
  linarith only [le_of_mul_le_mul_left c hc]

end Rati.Learning.BinaryLink
