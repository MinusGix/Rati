/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.Basic

/-!
# Unordered finite samples

Forgetting the order of a word reaches every multiset of its length.
-/

@[expose] public section
namespace Rati.Condensation.TwoReader.Histogram

variable {E : Type} {n : ℕ}

def bag (w : Fin n → E) : Sym E n :=
  Sym.mk (Finset.univ.val.map w) (by simp)

theorem bag_surjective (E : Type) (n : ℕ) : Function.Surjective (bag (E := E) (n := n)) := by
  rintro ⟨m,hm⟩
  have h : m.toList.length = n := by simpa using hm
  suffices ∀ (k : ℕ) (l : List E), l.length = k →
      ∃ w : Fin k → E, (bag w : Multiset E) = (l : Multiset E) by
    obtain ⟨w,e⟩ := this n m.toList h
    exact ⟨w,Sym.ext (e.trans m.coe_toList)⟩
  rintro k l rfl
  exact ⟨l.get,by simp [bag]⟩

theorem count_bag [DecidableEq E] (w : Fin n → E) (a : E) :
    (bag w : Multiset E).count a = (Finset.univ.filter fun i => w i = a).card := by
  rw [bag,Sym.coe_mk,Multiset.count_map]
  simp only [eq_comm (a := a)]
  rfl

end Rati.Condensation.TwoReader.Histogram
