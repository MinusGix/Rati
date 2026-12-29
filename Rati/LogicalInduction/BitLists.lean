/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitMap

/-!
# Programs on finite records

Addresses use binary notation. A traversal may enumerate the positions
of an existing record. In particular it can examine all prefixes at
polynomial cost.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

open Clock

variable {α β : Type} [Packed α] [Packed β]

theorem range_le (n : ℕ) : size (List.range n) ≤ n * (n+2) + 1 := by
  have h (i : ℕ) (hi : i ∈ List.range n) : size i ≤ n + 1 := by
    rw [size_nat]
    exact Nat.add_le_add_right ((size_self i).trans (List.mem_range.mp hi).le) 1
  simpa using map_le (f := fun i => i) h

namespace Fast

theorem length {l : α → List β} (h : Fast l) : Fast (fun x => (l x).length) := by
  have a : Fast (fun l : List β => l.length) := by
    apply basic .length (plus arg (num 1))
    · intro l
      simp only [Op.eval, pack_list, Cell.items_list, List.length_map]
      rfl
    · intro l
      exact Nat.add_le_add_right ((size_self l.length).trans (length_le l)) 1
  exact a.comp h

theorem range {l : α → List β} (h : Fast l) : Fast (fun x => List.range (l x).length) := by
  have a : Fast (fun l : List β => List.range l.length) := by
    apply basic .range (plus (times arg (plus arg (num 2))) (num 1))
    · intro l
      simp only [Op.eval, pack_list, Cell.items_list, List.length_map]
      rfl
    · intro l
      have hl := length_le l
      exact (range_le _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul hl (Nat.add_le_add_right hl 2)) 1)
  exact a.comp h

theorem take {l : α → List β} {n : α → ℕ} (h : Fast l) (k : Fast n) :
    Fast (fun x => (l x).take (n x)) := by
  have a : Fast (fun z : List β × ℕ => z.1.take z.2) := by
    apply basic .take arg
    · rintro ⟨l, n⟩
      simp only [Op.eval, pack_pair, pack_list, Cell.first, Cell.second, Cell.items_list,
        List.map_take]
      rfl
    · rintro ⟨l, n⟩
      rw [atSize, size_pair]
      exact (take_le l n).trans (by omega)
  exact a.comp (h.pair k)

theorem append {l r : α → List β} (h : Fast l) (k : Fast r) :
    Fast (fun x => l x ++ r x) := by
  have a : Fast (fun z : List β × List β => z.1 ++ z.2) := by
    apply basic .append arg
    · rintro ⟨l, r⟩
      simp only [Op.eval, pack_pair, pack_list, Cell.first, Cell.second, Cell.items_list,
        List.map_append]
    · rintro ⟨l, r⟩
      rw [atSize, size_pair]
      exact (append_le l r).trans (by omega)
  exact a.comp (h.pair k)

theorem cons {f : α → β} {l : α → List β} (h : Fast f) (k : Fast l) :
    Fast (fun x => f x :: l x) := by
  have a : Fast (fun z : β × List β => z.1 :: z.2) := basic .input arg
    (fun _ => rfl) (fun _ => le_rfl)
  exact a.comp (h.pair k)

theorem single {f : α → β} (h : Fast f) : Fast (fun x => [f x]) := h.cons (const [])

theorem range_succ {l : α → List β} (h : Fast l) :
    Fast (fun x => List.range ((l x).length + 1)) := by
  simpa only [List.range_succ] using h.range.append h.length.single

theorem readBit {l : α → List Bool} {n : α → ℕ} (h : Fast l) (k : Fast n) :
    Fast (fun x => (l x)[n x]?.getD false) := by
  have a : Fast (fun z : List Bool × ℕ => z.1[z.2]?.getD false) := by
    apply basic .readBit (num 1)
    · rintro ⟨l, n⟩
      simp only [Op.eval, pack_pair, pack_list, Cell.first, Cell.second, Cell.items_list,
        List.getElem?_map]
      change Cell.bit (((l[n]?.map pack).getD .nil).flag) = Cell.bit (l[n]?.getD false)
      cases l[n]? <;> rfl
    · exact fun _ => le_rfl
  exact a.comp (h.pair k)

theorem tail {l : α → List β} (h : Fast l) : Fast (fun x => (l x).tail) := by
  have a : Fast (fun l : List β => l.tail) := by
    apply basic .tail arg
    · intro l
      cases l <;> simp only [Op.eval, pack_list, Cell.items_list] <;> rfl
    · intro l
      cases l <;> simp only [atSize, List.tail_nil, List.tail_cons, size_cons] <;> omega
  exact a.comp h

end Fast

end Rati.LogicalInduction.BitCost
