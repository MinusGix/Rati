/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchListing

/-!
# Two possible guarantees that cannot be combined

One primitive recursive enumeration gives exactly the test family, with
no irrelevant candidates. It admits a computable online price program.
It also admits an online price rule with a common wealth bound, since the
first true bit identifies the path. Yet even computing the side of the
quote and providing the uniform guarantee at once is impossible.
-/

namespace Rati.LogicalInduction.Branching.Effective.Listing

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_complete evaln_mono exists_code)

variable {i : ℕ} {a : Job} {s t : ℕ}

private theorem completed (hit : output (a, t) i = true) :
    ∃ v, run (a, t) (a.2+1) = some v := by
  unfold output at hit
  cases e : run (a, t) (a.2+1) with
  | none => simp [e, unpack, List.getD_eq_getElem?_getD] at hit
  | some v => exact ⟨v, rfl⟩

private theorem name (hit : output (a, t) i = true) :
    encode a ≤ i ∧ output (a, t) (encode a) = true ∧
    ∀ j < encode a, output (a, t) j = false := by
  obtain ⟨v, done⟩ := completed hit
  obtain ⟨u, rfl⟩ := named done
  have part (j) (hj : j ≤ encode a) :
      output (a, t) j = unpack (marker (encode a)) j := by
    simp only [output, done, Option.getD_some, unpack, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show j < (marker (encode a)).length by simp; omega)]
  have low (j) (hj : j < encode a) : output (a, t) j = false := by
    rw [part j hj.le, unpack, marker, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  refine ⟨le_of_not_gt fun h => by rw [low i h] at hit; contradiction, ?_, low⟩
  rw [part _ le_rfl, unpack, marker, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private theorem fixed (yes : output (a, t) i = true) (also : output (a, s) i = true) :
    output (a, t) = output (a, s) := by
  obtain ⟨v, hv⟩ := completed yes
  obtain ⟨w, hw⟩ := completed also
  have e := Option.some.inj
    ((persist (le_max_left t s) hv).symm.trans (persist (le_max_right t s) hw))
  subst w
  simp [output, hv, hw]

private theorem identify {p : Path} (r q : Trial)
    (h : Same (output r) p i) (hk : output r i = true)
    (l : Same (output q) p i) (hj : output q i = true) : output r = output q := by
  obtain ⟨a, t⟩ := r
  obtain ⟨u, s⟩ := q
  have same := (h.trans l.symm).next (hk.trans hj.symm)
  obtain ⟨le, a1, a0⟩ := name hk
  obtain ⟨le', b1, b0⟩ := name hj
  rcases lt_trichotomy (encode a) (encode u) with lt | eq | gt
  · have bad := same _ (Nat.lt_succ_of_le le)
    rw [a1, b0 _ lt] at bad
    contradiction
  · obtain rfl := encode_injective eq
    exact fixed hk hj
  have bad := same _ (Nat.lt_succ_of_le le')
  rw [b1, a0 _ gt] at bad
  contradiction

theorem marked (p : Path) (i : ℕ) : (child paths p i true).Subsingleton := by
  rintro _ ⟨⟨⟨k, rfl⟩, h⟩, hk⟩ _ ⟨⟨⟨j, rfl⟩, l⟩, hj⟩
  change Same (row k) p i at h
  change Same (row j) p i at l
  exact identify (ofNat Trial k) (ofNat Trial j) h hk l hj

theorem rank_one : ¬ Splits paths 2 := by
  intro h
  cases h with
  | fork p i _ right =>
    cases right with
    | fork q j a b =>
      obtain ⟨x, hx, ex⟩ := a.live
      obtain ⟨y, hy, ey⟩ := b.live
      have eq := congrFun (marked p i hx.1 hy.1) j
      rw [ex, ey] at eq
      contradiction

theorem no_uniform_bits : ¬ UniformBits paths := by
  rintro ⟨g, d, c, bound⟩
  obtain ⟨x, hx, i, lt⟩ := against g c d
  exact lt.not_ge (bound x hx i)

theorem separate (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] :
    Readable R paths ∧ Uniform R paths ∧ ¬ UniformReadable R paths :=
  ⟨readable_iff.mpr ⟨row, row_prim.to_comp, fun _ hx => hx⟩,
    uniform_iff_splits.mpr ⟨1, rank_one⟩,
    fun h => no_uniform_bits (uniform_readable_iff.mp h)⟩

end Rati.LogicalInduction.Branching.Effective.Listing
