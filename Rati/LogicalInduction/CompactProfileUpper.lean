/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileClosure
import Rati.LogicalInduction.CompactMarket

/-!
# Upper bounds on the complexity of market safety

Use an arbitrary binary parameter for prices, orders, or evidence.
The condition at each individual date and world must read only
finitely many bits at each input. There are no countability or
computability assumptions on the worlds or the language.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

variable {R World I : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [Archimedean R] {T : Table ℕ Bool I World R}

def Bounded (T : Table ℕ Bool I World R) (i : I) (f : R → R) : Set Bits :=
  {u | ∃ B, ∀ n w, w ∈ (T i n u).live → f ((T i n u).mark w) ≤ B}

def Passes (T : Table ℕ Bool I World R) (i : I) : Set Bits :=
  {u | ¬ ((∃ A, ∀ n w, w ∈ (T i n u).live → -A ≤ (T i n u).mark w) ∧
    ∀ B, ∃ n w, w ∈ (T i n u).live ∧ B < (T i n u).mark w)}


theorem bounded (read : Pointwise T) (i : I) (f : R → R) : FSigma (Bounded T i f) := by
  let E (k : ℕ) (z : ℕ × World) : Set Bits :=
    {u | z.2 ∈ (T i z.1 u).live → f ((T i z.1 u).mark z.2) ≤ k}
  refine ⟨fun k => {u | ∀ z, u ∈ E k z}, fun k => closed_all fun z => ?_, fun u => ?_⟩
  · exact closed_test (read i z) (fun x => x.1 → f x.2 ≤ k)
  constructor
  · rintro ⟨b, cap⟩
    obtain ⟨n, le⟩ := exists_nat_ge b
    exact ⟨n, fun z hw => (cap _ _ hw).trans le⟩
  rintro ⟨n, all⟩
  exact ⟨n, fun j w => all (j, w)⟩

omit [Archimedean R] in
theorem passes_iff (i : I) (u : Bits) :
    u ∈ Passes T i ↔ u ∈ Bounded T i id ∨ u ∉ Bounded T i Neg.neg := by
  have high : u ∈ Bounded T i id ↔
      ¬ ∀ B, ∃ n w, w ∈ (T i n u).live ∧ B < (T i n u).mark w := by
    push Not
    rfl
  have low : u ∈ Bounded T i Neg.neg ↔
      ∃ A, ∀ n w, w ∈ (T i n u).live → -A ≤ (T i n u).mark w := by
    simp only [Bounded, Set.mem_ofPred_eq, neg_le]
  rw [high, low]
  exact not_and_or.trans or_comm

theorem single (read : Pointwise T) (i : I) : Single (Passes T i) :=
  ⟨_, _, bounded read i id, bounded read i Neg.neg, passes_iff _⟩

theorem funded (read : Pointwise T) (i : I)
    (floor : ∀ u, ∃ A, ∀ n w, w ∈ (T i n u).live → -A ≤ (T i n u).mark w) :
    FSigma (Passes T i) := by
  suffices Passes T i = Bounded T i id by rw [this]; exact bounded read i id
  ext u
  rw [passes_iff]
  have hit : u ∈ Bounded T i Neg.neg := by
    obtain ⟨a, low⟩ := floor u
    exact ⟨a, fun n w hw => neg_le.mp (low n w hw)⟩
  simp [hit]

theorem countable {U : Table ℕ Bool ℕ World R} (read : Pointwise U) :
    PiThree {u | Safe U u} :=
  PiThree.all (A := Passes U) fun i => (single read i).both.1

theorem finite [Finite I] (read : Pointwise T) : PiThree {u | ¬ Safe T u} := by
  have eq : {u | ¬ Safe T u} = {u | ∃ i, u ∈ (Passes T i)ᶜ} := by
    ext
    exact not_forall
  rw [eq]
  exact PiThree.some_mem fun i => (single read i).both.2

end Rati.LogicalInduction.Compact.Profile
