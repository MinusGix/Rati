/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous draws on a finite affine plane

Take enough full columns that each position has m other points
on its assigned line. Keep any remaining positions in partial columns.
The line through (x,y) has slope x, so no line is assigned twice.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal
open Function

/-- Each output reads m other inputs. Its whole neighborhood,
including its own letter, meets each other neighborhood at most once. -/
structure Arrangement (n m : ℕ) where
  pick : Fin n → Fin m → Fin n
  inj : ∀ i, Injective (pick i)
  other : ∀ i a, pick i a ≠ i
  meet : ∀ {i j}, i ≠ j → ∀ x y, (pick i x = j ∨ ∃ a, pick j a = pick i x) →
    (pick i y = j ∨ ∃ a, pick j a = pick i y) → x = y

namespace Arrangement
variable {F : Type} [Field F] {i j z w : F × F} {n m : ℕ}

private def through (i z : F × F) := z.2 = i.2 + i.1 * (z.1 - i.1)

private theorem cross (ne : i ≠ j) (a : through i z) (b : through j z)
    (c : through i w) (d : through j w) : z = w := by
  unfold through at *
  have e : i.1 ≠ j.1 := by
    intro h
    rw [h] at a
    exact ne (Prod.ext h (add_right_cancel (a.symm.trans b)))
  have p : (i.1 - j.1) * (z.1 - w.1) = 0 := by
    linear_combination b - a + c - d
  have l := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr e))
  exact Prod.ext l (by rw [a, c, l])

private theorem grid [Fintype F] (l : (m + 1) * Fintype.card F ≤ n)
    (u : n ≤ Fintype.card F * Fintype.card F) : Nonempty (Arrangement n m) := by
  classical
  have v : m + 1 ≤ Fintype.card F :=
    Nat.le_of_mul_le_mul_right (l.trans u) Fintype.card_pos
  obtain ⟨S, _, _, y⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ : Finset F)) (by simp : (∅ : Finset F).card ≤ m + 1)
      (by simpa using v)
  let A := S ×ˢ (Finset.univ : Finset F)
  obtain ⟨T, z, _, h⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
    (by simpa [A, y] using l) (by simpa using u)
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq (by simpa using h)).symm
  let p (i : Fin n) : F × F := (e i).val
  have j : Injective p := Subtype.val_injective.comp e.injective
  have row (i : Fin n) : ∃ f : Fin m → Fin n,
      Injective f ∧ ∀ a, f a ≠ i ∧ through (p i) (p (f a)) := by
    have c : m ≤ (S.erase (p i).1).card := by
      by_cases a : (p i).1 ∈ S
      · have := Finset.card_erase_add_one a
        omega
      rw [Finset.erase_eq_of_notMem a, y]
      omega
    obtain ⟨b⟩ := Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_fin, Fintype.card_coe] using c :
        Fintype.card (Fin m) ≤ Fintype.card (S.erase (p i).1))
    let pos (a : Fin m) : T :=
      ⟨((b a).val, (p i).2 + (p i).1 * ((b a).val - (p i).1)),
        z (Finset.mem_product.mpr ⟨(Finset.mem_erase.mp (b a).property).2, Finset.mem_univ _⟩)⟩
    refine ⟨e.symm ∘ pos, e.symm.injective.comp (fun a c h =>
      b.injective (Subtype.ext (congrArg (fun w : T => w.val.1) h))), fun a => ?_⟩
    have r : p (e.symm (pos a)) = (pos a).val := by simp [p]
    refine ⟨fun t => ?_, ?_⟩
    · exact (Finset.mem_erase.mp (b a).property).1
        (congrArg Prod.fst (r.symm.trans (congrArg p t)))
    change through (p i) (p (e.symm (pos a)))
    rw [r]
    rfl
  choose f h g using row
  refine ⟨f, h, fun i a => (g i a).1, ?_⟩
  have self (i) : through (p i) (p i) := by simp [through]
  have point (i x j) (k : f i x = j ∨ ∃ a, f j a = f i x) :
      through (p j) (p (f i x)) := by
    rcases k with rfl | ⟨a, t⟩
    · exact self _
    rw [← t]
    exact (g j a).2
  exact fun _ _ ne x y d b => h _ (j (cross (j.ne ne) (g _ x).2 (point _ x _ d)
    (g _ y).2 (point _ y _ b)))

theorem prime {p : ℕ} (a : p.Prime) (l : (m + 1) * p ≤ n) (u : n ≤ p * p) :
    Nonempty (Arrangement n m) := by
  let _ : Fact p.Prime := ⟨a⟩
  exact grid (F := ZMod p) (by simpa [ZMod.card] using l) (by simpa [ZMod.card] using u)

theorem large (l : (2 * (m + 1)) ^ 2 ≤ n) : Nonempty (Arrangement n m) := by
  rw [sq] at l
  have w := Nat.le_sqrt.mpr l
  obtain ⟨p, q, h, b⟩ := Nat.exists_prime_lt_and_le_two_mul n.sqrt (by omega)
  refine prime q ?_ ((Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul h h))
  calc
    _ ≤ (m + 1) * (2 * n.sqrt) := Nat.mul_le_mul_left _ b
    _ = (2 * (m + 1)) * n.sqrt := by rw [mul_left_comm, mul_assoc]
    _ ≤ n := (Nat.mul_le_mul_right _ w).trans (Nat.sqrt_le _)

end Arrangement

end Rati.Condensation.Law.Marginal
