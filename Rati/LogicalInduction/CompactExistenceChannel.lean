/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceCover

/-!
# Reading a witness from scattered cells

A sequence of distinct cells can carry an arbitrary sequence of
symbols as long as each menu has room for the alphabet. The reading
dates need not increase. All cells may even lie on the same date.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}
variable {α : Type*} {F : Bits → I → Path → Bits}

structure Channel (D : Prices) (α : Type*) where
  cell : ℕ → ℕ × ℕ
  get : ℕ → ℚ → α
  all : ∀ a : ℕ → α, ∃ P, Admits D P ∧ ∀ n, get n (P (cell n).1 (cell n).2) = a n

theorem channel [Nonempty α] (live : Live D)
    (c : ℕ → ℕ × ℕ) (distinct : Function.Injective c)
    (code : ℕ → α → ℚ) (inj : ∀ n, Function.Injective (code n))
    (allowed : ∀ n x, code n x ∈ D (c n).1 (c n).2) :
    Nonempty (Channel D α) := by
  classical
  obtain ⟨Q, ok⟩ := live
  refine ⟨c, fun n => Function.invFun (code n), fun a => ?_⟩
  let x := Function.extend c (fun n => code n (a n)) (Function.uncurry Q)
  have eq (n) : x (c n) = code n (a n) := distinct.extend_apply _ _ n
  refine ⟨Function.curry x, fun i j => ?_, fun n => ?_⟩
  · have legal (z : ℕ × ℕ) : x z ∈ D z.1 z.2 := by
      by_cases hit : ∃ n, c n = z
      · obtain ⟨n, rfl⟩ := hit
        rw [eq]
        exact allowed _ _
      simp only [x, Function.extend, dite_eq_right hit]
      exact ok _ _
    exact legal (i, j)
  change Function.invFun (code n) (x (c n)) = a n
  rw [eq]
  exact Function.leftInverse_invFun (inj n) _

theorem digits_channel (live : Live D) (many : (Wide D).Infinite) :
    Nonempty (Channel D ℕ) := by
  let f := Set.Infinite.natEmbedding _ many
  let c (i) := (f i).val
  have distinct : Function.Injective c := fun _ _ eq => f.injective (Subtype.ext eq)
  have big (i) : (D (c i).1 (c i).2).Infinite := (f i).property
  let g (i) := Set.Infinite.natEmbedding _ (big i)
  exact channel live c distinct (fun i n => (g i n).val)
    (fun i _ _ eq => (g i).injective (Subtype.ext eq)) (fun i n => (g i n).property)

theorem bits_channel (live : Live D) (many : (Many D).Infinite) :
    Nonempty (Channel D Bool) := by
  let f := Set.Infinite.natEmbedding _ many
  let c (i) := (f i).val
  have distinct : Function.Injective c := fun _ _ eq => f.injective (Subtype.ext eq)
  have two (i) : ∃ q ∈ D (c i).1 (c i).2, ∃ r ∈ D (c i).1 (c i).2, q ≠ r := (f i).property
  choose q l r h ne using two
  refine channel live c distinct (fun i b => if b then q i else r i) ?_ ?_
  · intro i a b eq
    cases a <;> cases b <;> simp [ne i, (ne i).symm] at eq ⊢
  intro i b
  cases b
  · exact h i
  exact l i

namespace Channel

variable (c : Channel D α)

def data (P : Path) (n : ℕ) := c.get n (P (c.cell n).1 (c.cell n).2)

def view (f : α → ℚ) (P : Path) : Path := fun j _ => f (c.data P j)

/-- Wait until every required cell of the simulated prefix is available. -/
def clock (n : ℕ) := n + (range n).sup (fun j => (c.cell j).1)

theorem increasing : StrictMono c.clock := by
  intro n m lt
  exact Nat.add_lt_add_of_lt_of_le lt (sup_mono (range_mono lt.le))

theorem ready (lt : j < n) : (c.cell j).1 < c.clock n := by
  have le : (c.cell j).1 ≤ (range n).sup (fun i => (c.cell i).1) :=
    le_sup (f := fun i => (c.cell i).1) (mem_range.mpr lt)
  unfold clock
  omega

theorem data_onto (a : ℕ → α) : ∃ P, Admits D P ∧ c.data P = a := by
  obtain ⟨P, ok, law⟩ := c.all a
  exact ⟨P, ok, funext law⟩

end Channel

end Existence

end Rati.LogicalInduction.Compact
