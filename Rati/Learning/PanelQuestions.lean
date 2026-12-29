/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Panel
import Rati.Learning.Subsample

/-!
# One fixed yes-or-no question per person

Give a positive fraction of the panel to each record length k.
Cycle through the possible records at that length. Each person
says whether their record starts with their assigned value.
The public assignment is independent of the parameter, panel size,
desired precision and subsequent use of the evidence.
-/

noncomputable section
namespace Rati.Learning.Panel.OneBit
open Filter Set Classification
open scoped Topology

/-- The even positions, then the even positions among those remaining,
and so on. Positions are numbered from zero. -/
def stripe : ℕ → ℕ → ℕ
  | 0, j => 2 * j
  | k + 1, j => 2 * stripe k j + 1

theorem stripe_eq {k l i j : ℕ} (h : stripe k i = stripe l j) : k = l ∧ i = j := by
  induction k generalizing l with
  | zero =>
    cases l <;> simp only [stripe] at h <;> omega
  | succ k ih =>
    cases l with
    | zero => simp only [stripe] at h; omega
    | succ l =>
      rw [stripe, stripe] at h
      obtain ⟨a, e⟩ := ih (l := l) (by omega)
      exact ⟨congrArg Nat.succ a, e⟩

theorem stripe_lt (k j : ℕ) : stripe k j < 2 ^ (k + 1) * (j + 1) := by
  induction k with
  | zero => simp only [stripe, zero_add, pow_one]; omega
  | succ k ih =>
    rw [stripe, pow_succ, mul_right_comm]
    omega

variable {Θ : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)]
    {k n L N : ℕ}

def person (y : E k) (j : ℕ) : ℕ :=
  stripe k (Fintype.card (E k) * j + (Fintype.equivFin (E k) y).val)

theorem person_eq {y z : E k} {i j : ℕ} (h : person y i = person z j) :
    y = z ∧ i = j := by
  have g := (stripe_eq h).2
  let f := Fintype.equivFin (E k)
  have e := congrArg (fun a => a % Fintype.card (E k)) g
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (Fintype.equivFin (E k) y).isLt,
    Nat.mod_eq_of_lt (Fintype.equivFin (E k) z).isLt] at e
  have a : y = z := f.injective (Fin.ext e)
  subst z
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.zero_le _ |>.trans_lt (f y).isLt)
    (Nat.add_right_cancel g)⟩

/-- A sufficient number of people for L independent answers to
each length-k question. -/
def cost (E : ℕ → Type*) [∀ n, Fintype (E n)] (k L : ℕ) :=
  2 ^ (k + 1) * (Fintype.card (E k) * L)

theorem person_lt (y : E k) {j : ℕ} (hj : j < L) : person y j < cost E k L := by
  apply lt_of_lt_of_le (stripe_lt k _)
  apply Nat.mul_le_mul_left
  have e := (Fintype.equivFin (E k) y).isLt
  have h := Nat.mul_le_mul_left (Fintype.card (E k)) hj
  rw [Nat.mul_succ] at h
  omega

/-- The public positions carrying answers to one question. -/
def group (y : E k) (h : cost E k L ≤ N) : Fin L ↪ Fin N where
  toFun i := ⟨person y i.val, (person_lt y i.isLt).trans_le h⟩
  inj' _ _ e := Fin.ext (person_eq (congrArg Fin.val e)).2

variable [∀ n, DecidableEq (E n)] (P : Design Θ E)

open Classical in
def answer (i : ℕ) (a : E n) : Bool :=
  decide (∃ (l : ℕ) (h : l ≤ n) (z : E l) (j : ℕ), person z j = i ∧ P.take h a = z)

theorem answer_eq (a : E n) (h : k ≤ n) (y : E k) (j : ℕ) :
    answer P (person y j) a = decide (P.take h a = y) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [answer, decide_eq_true_eq]
  constructor
  · rintro ⟨l, p, z, i, e, g⟩
    obtain rfl := (stripe_eq e).1
    exact g.trans (person_eq e).1
  exact fun g => ⟨k, h, y, j, rfl, g⟩

def messages (w : Fin N → E n) : Fin N → Bool := fun i => answer P i.val (w i)

theorem messages_group (w : Fin N → E n) (h : k ≤ n) (u : cost E k L ≤ N)
    (y : E k) (j : Fin L) :
    messages P w (group y u j) = decide (P.take h (w (group y u j)) = y) :=
  answer_eq P _ h y j.val

end Rati.Learning.Panel.OneBit
