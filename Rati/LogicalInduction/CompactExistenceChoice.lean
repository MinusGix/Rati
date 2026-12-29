/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceSimulation
import Rati.LogicalInduction.CompactExistenceDiagonal

/-!
# An analytic cover with no Borel choice of side

Two tree tests read disjoint addresses from the same input. A side
of the cover asks the second tree to simulate the first, or vice
versa. A Borel choice would code both itself and its complement
into these two trees. At this code the proposed direction must
transfer an infinite branch to a tree without one.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)
namespace Comparison

variable {L M : Bits → Test} {u v : Bits} {s t : Node}

def slot (b : Bool) (u : Bits) (s : Node) := Encodable.encode (b, address u s)

def side (b : Bool) (u : Bits) (s : Node) := u (slot b u s) = true

theorem side_read (b) : LocalRule (side b) := by
  intro s u
  refine ⟨insert (slot b u s) (range s.length), fun v eq => ?_⟩
  have agree : Profile.word u s.length = Profile.word v s.length :=
    congrArg List.ofFn (funext fun j : Fin s.length =>
      eq j (mem_insert_of_mem (mem_range.mpr j.isLt)))
  have same : slot b u s = slot b v s := by unfold slot address; rw [agree]
  dsimp only [side]
  rw [eq _ (mem_insert_self ..), same]

theorem pair_code (A : Bool → Set Bits) (h : ∀ b, Analytic (A b)) :
    ∃ e, ∀ b, e ∈ A b ↔ Through (side b e) := by
  classical
  choose L level law using fun b => (h b).tree
  let e (i) := decide (∃ b u s, slot b u s = i ∧ L b u s)
  have same (b s) : L b e s ↔ side b e s := by
    constructor
    · exact fun hit => decide_eq_true ⟨b, e, s, rfl, hit⟩
    intro hit
    obtain ⟨c, v, t, eq, ok⟩ := of_decide_eq_true hit
    obtain ⟨rfl, key⟩ := Prod.mk.inj (Encodable.encode_injective eq)
    obtain ⟨rfl, matchBits⟩ := address_eq key
    exact (level _ _ v e matchBits).mp ok
  exact ⟨e, fun b => (law b e).trans
    (exists_congr fun a => forall_congr' fun n => same b (node a n))⟩

def left := matchable (side true) (side false)

def right := matchable (side false) (side true)

theorem left_analytic : Analytic left := analytic (side_read _) (side_read _)

theorem right_analytic : Analytic right := analytic (side_read _) (side_read _)

theorem cover (u : Bits) : u ∈ left ∨ u ∈ right := total _ _ _ _

theorem no_split {S : Set Bits} (h : Borel S)
    (yes : S ⊆ left) (no : Sᶜ ⊆ right) : False := by
  let A (b : Bool) := if b then S else Sᶜ
  have good (b) : Analytic (A b) := by
    cases b
    · exact h.both.2
    exact h.both.1
  obtain ⟨e, law⟩ := pair_code A good
  have first : e ∈ S ↔ Through (side true e) := law true
  have second : e ∉ S ↔ Through (side false e) := law false
  by_cases hit : e ∈ S
  · exact second.mpr (transfer (yes hit) (first.mp hit)) hit
  exact hit (first.mpr (transfer (no hit) (second.mp hit)))

end Comparison

end Existence

end Rati.LogicalInduction.Compact
