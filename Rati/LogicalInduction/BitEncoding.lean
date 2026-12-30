/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitWidth
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Data.Rat.Encodable

/-!
# Binary data and polynomial clocks

An instruction can manipulate only finite trees. Input, work space and
output use the same size measure. In particular a natural number is
charged in binary, a list pays for all its elements and a rational pays
for both of its reduced fields up to a fixed factor.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

inductive Cell where
  | nil
  | pair (a b : Cell)
  | bit (b : Bool)
  | nat (i : ℕ)
  | rat (q : ℚ)
  deriving Countable

def Cell.bits : Cell → ℕ
  | .nil => 1
  | .pair x y => x.bits + y.bits + 1
  | .bit _ => 1
  | .nat i => i.size + 1
  | .rat q => width q + 1

def Cell.list : List Cell → Cell
  | [] => .nil
  | a :: l => .pair a (list l)

def Cell.items : Cell → List Cell
  | .pair x y => x :: y.items
  | _ => []

@[simp] theorem Cell.items_list (l : List Cell) : (list l).items = l := by
  induction l <;> simp_all [items, list]

class Packed (α : Type) where
  pack : α → Cell
  inj : Function.Injective pack

export Packed (pack)

variable {α β : Type} [Packed α] [Packed β]

instance : Packed Bool := ⟨Cell.bit, fun _ _ h => Cell.bit.inj h⟩
instance : Packed ℕ := ⟨Cell.nat, fun _ _ h => Cell.nat.inj h⟩
instance : Packed ℚ := ⟨Cell.rat, fun _ _ h => Cell.rat.inj h⟩

instance : Packed (α × β) where
  pack x := Cell.pair (pack x.1) (pack x.2)
  inj := by
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    obtain ⟨e, f⟩ := Cell.pair.inj h
    exact Prod.ext (Packed.inj e) (Packed.inj f)

instance : Packed (List α) where
  pack l := Cell.list (l.map pack)
  inj := by
    intro l m h
    have e := congrArg Cell.items h
    simp only [Cell.items_list] at e
    exact List.map_injective_iff.mpr Packed.inj e

def size (x : α) : ℕ := (pack x).bits

@[simp] theorem pack_pair (x : α) (y : β) : pack (x,y) = Cell.pair (pack x) (pack y) := rfl

@[simp] theorem pack_list (l : List α) : pack l = Cell.list (l.map pack) := rfl

@[simp] theorem size_pair (x : α) (y : β) : size (x,y) = size x + size y + 1 := rfl

@[simp] theorem size_bool (x : Bool) : size x = 1 := rfl
@[simp] theorem size_nat (n : ℕ) : size n = n.size + 1 := rfl
@[simp] theorem size_rat (q : ℚ) : size q = width q + 1 := rfl
@[simp] theorem size_nil : size ([] : List α) = 1 := rfl

@[simp] theorem size_cons (x : α) (l : List α) :
    size (x :: l) = size x + size l + 1 := rfl

theorem length_le (l : List α) : l.length ≤ size l := by
  induction l <;> simp only [List.length_nil, List.length_cons, size_cons] <;> omega

theorem member_le {x : α} {l : List α} (h : x ∈ l) : size x ≤ size l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [size_cons]
    rcases List.mem_cons.mp h with rfl|ht
    · omega
    · have := ih ht
      omega

theorem append_le (l m : List α) : size (l ++ m) ≤ size l + size m := by
  induction l <;> simp only [List.nil_append, List.cons_append, size_cons] <;> omega

theorem take_le (l : List α) (n : ℕ) : size (l.take n) ≤ size l := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.take_succ_cons, size_cons]
      have := ih n
      omega

theorem size_word (w : List Bool) : size w = 2*w.length + 1 := by
  induction w <;> simp only [size_nil, size_cons, List.length_nil, List.length_cons,
    size_bool]
  omega

/-- Polynomials with natural coefficients, including constants. -/
inductive Clock where
  | arg
  | num (k : ℕ)
  | plus (a b : Clock)
  | times (a b : Clock)
  deriving Countable

namespace Clock

def atSize : Clock → ℕ → ℕ
  | arg, n => n
  | num k, _ => k
  | plus a b, n => a.atSize n + b.atSize n
  | times a b, n => a.atSize n * b.atSize n

theorem mono (a : Clock) : Monotone a.atSize := by
  induction a with
  | arg => exact monotone_id
  | num _ => exact monotone_const
  | plus _ _ h k => exact fun _ _ e => Nat.add_le_add (h e) (k e)
  | times _ _ h k => exact fun _ _ e => Nat.mul_le_mul (h e) (k e)

def subst : Clock → Clock → Clock
  | arg, c => c
  | num k, _ => num k
  | plus a b, c => plus (a.subst c) (b.subst c)
  | times a b, c => times (a.subst c) (b.subst c)

@[simp] theorem at_subst (a b : Clock) (n : ℕ) :
    (a.subst b).atSize n = a.atSize (b.atSize n) := by
  induction a <;> simp_all [subst, atSize]

def power (a : Clock) : ℕ → Clock
  | 0 => num 1
  | k+1 => times (a.power k) a

@[simp] theorem at_power (a : Clock) (k n : ℕ) :
    (a.power k).atSize n = a.atSize n ^ k := by
  induction k <;> simp_all [power, atSize, pow_succ]

end Clock

end Rati.LogicalInduction.BitCost
