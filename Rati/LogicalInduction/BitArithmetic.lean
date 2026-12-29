/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitLists
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs

/-!
# Programs for cumulative stakes and likelihoods

Both reductions traverse a list of rational numbers. Each intermediate
sum or product has linear bit length in the total input size. This justifies
a polynomial tariff for these instructions even with unrelated denominators.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

open Clock

variable {α : Type} [Packed α]

theorem width_list_le (l : List ℚ) : (l.map width).sum ≤ size l := by
  induction l <;> simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    size_cons, size_rat] <;> omega

theorem pack_numbers (l : List ℚ) : ((pack l).items.map Cell.number) = l := by
  rw [pack_list, Cell.items_list, List.map_map]
  exact List.map_id _

theorem sum_range_eq (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem prod_range_eq (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      Finset.prod_range_succ]; simp

namespace Fast

variable {f g : α → ℚ} {l : α → List ℚ}

theorem sum (h : Fast l) : Fast (fun x => (l x).sum) := by
  have a : Fast (fun l : List ℚ => l.sum) := by
    apply basic .sum (plus arg (num 3))
    · intro l
      rw [Op.eval, pack_numbers]
      rfl
    · intro l
      simp only [size_rat, atSize]
      have := width_sum l
      have := width_list_le l
      omega
  exact a.comp h

theorem prod (h : Fast l) : Fast (fun x => (l x).prod) := by
  have a : Fast (fun l : List ℚ => l.prod) := by
    apply basic .prod (plus arg (num 3))
    · intro l
      rw [Op.eval, pack_numbers]
      rfl
    · intro l
      simp only [size_rat, atSize]
      have := width_prod l
      have := width_list_le l
      omega
  exact a.comp h

theorem add (h : Fast f) (k : Fast g) : Fast (fun x => f x + g x) := by
  have a : Fast (fun z : ℚ × ℚ => z.1 + z.2) := by
    apply basic .add arg (fun _ => rfl)
    rintro ⟨p, q⟩
    simp only [size_pair, size_rat, atSize]
    have := width_add p q
    omega
  exact a.comp (h.pair k)

theorem mul (h : Fast f) (k : Fast g) : Fast (fun x => f x * g x) := by
  have a : Fast (fun z : ℚ × ℚ => z.1 * z.2) := by
    apply basic .mul arg (fun _ => rfl)
    rintro ⟨p, q⟩
    simp only [size_pair, size_rat, atSize]
    have := width_mul p q
    omega
  exact a.comp (h.pair k)

theorem inv (h : Fast f) : Fast (fun x => (f x)⁻¹) := by
  have a : Fast (fun q : ℚ => q⁻¹) := basic .inv arg (fun _ => rfl)
    (fun q => Nat.add_le_add_right (width_inv q) 1)
  exact a.comp h

theorem div (h : Fast f) (k : Fast g) : Fast (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

theorem neg (h : Fast f) : Fast (fun x => -f x) := by
  simpa only [neg_one_mul] using (const (-1 : ℚ)).mul h

theorem sub (h : Fast f) (k : Fast g) : Fast (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem le (h : Fast f) (k : Fast g) : Fast (fun x => decide (f x ≤ g x)) := by
  have a : Fast (fun z : ℚ × ℚ => decide (z.1 ≤ z.2)) :=
    basic .le (num 1) (fun _ => rfl) (fun _ => le_rfl)
  exact a.comp (h.pair k)

theorem min (h : Fast f) (k : Fast g) : Fast (fun x => min (f x) (g x)) := by
  simpa only [min_def] using Fast.ite (P := fun x => f x ≤ g x) (h.le k) h k

theorem max (h : Fast f) (k : Fast g) : Fast (fun x => max (f x) (g x)) := by
  simpa only [max_def] using Fast.ite (P := fun x => f x ≤ g x) (h.le k) k h

variable {i j : α → ℕ}

theorem eqNat (h : Fast i) (k : Fast j) : Fast (fun x => decide (i x = j x)) := by
  have a : Fast (fun z : ℕ × ℕ => decide (z.1 = z.2)) :=
    basic .eqNat (num 1) (fun _ => rfl) (fun _ => le_rfl)
  exact a.comp (h.pair k)

theorem less (h : Fast i) (k : Fast j) : Fast (fun x => decide (i x < j x)) := by
  have a : Fast (fun z : ℕ × ℕ => decide (z.1 < z.2)) :=
    basic .less (num 1) (fun _ => rfl) (fun _ => le_rfl)
  exact a.comp (h.pair k)

theorem asRat (h : Fast i) : Fast (fun x => (i x : ℚ)) := by
  have a : Fast (fun n : ℕ => (n : ℚ)) := by
    apply basic .asRat (plus arg (num 2)) (fun _ => rfl)
    intro n
    simp [atSize, width, Nat.size_one]
  exact a.comp h

end Fast

end Rati.LogicalInduction.BitCost
