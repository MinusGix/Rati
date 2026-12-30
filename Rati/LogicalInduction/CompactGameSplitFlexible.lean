/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPairRows
import Rati.LogicalInduction.CompactGameEndpoints

/-!
# Which price coordinates can receive arbitrary labels?

Follow an approach to the target price through allowed rows.
Each coordinate is either eventually equal to its target or can
simultaneously avoid every finite list of forbidden values.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

namespace Split

open PairCode
open Reports
open Filter

variable {G : Set (Φ → ℚ)} {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {tag : Cell Φ → Label}

def Fixed (u : Ultrafilter (Φ → ℚ)) (p : Φ → ℚ) (i : Φ) :=
  ∀ᶠ (r : Φ → ℚ) in u, r i = p i

theorem approach (lim : Approaches u p) (j : Φ) {ε : ℚ} (pos : 0 < ε) :
    ∀ᶠ (r : Φ → ℚ) in u, |p j - r j| ≤ ε := by
  simpa only [Universal.value_single, one_mul] using
    lim.affine (Finsupp.single j 1) pos

theorem free (lim : Approaches u p) {j : Φ} (varies : ¬ Fixed u p j) (x : ℚ) :
    ∀ᶠ (r : Φ → ℚ) in u, r j ≠ x := by
  by_cases eq : x = p j
  · subst x
    exact Ultrafilter.eventually_not.mpr varies
  have pos := half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm eq)))
  exact (approach lim j pos).mono fun r near same => by
    rw [same] at near
    linarith only [near, pos]

theorem flexible (lim : Approaches u p) (fit : ∀ᶠ r in u, r ∈ G)
    (varies : ∀ j ∈ F, ¬ Fixed u p j) : Flexible G F := by
  intro S
  have all : ∀ᶠ (r : Φ → ℚ) in u, ∀ j ∈ F, (j, r j) ∉ S := by
    apply (eventually_all_finset F).mpr
    intro j hj
    have none : ∀ᶠ (r : Φ → ℚ) in u, ∀ x ∈ S, r j ≠ x.2 :=
      (eventually_all_finset S).mpr fun x _ => free lim (varies j hj) x.2
    exact none.mono fun r h mem => h _ mem rfl
  exact (fit.and all).exists

/-- A test may constrain prices exactly on one finite set and
approximately on a second, with arbitrary preexisting row coupling. -/
abbrev Box (Φ : Type*) := ℕ × Finset (Cell Φ) × Finset (Cell Φ) × ℚ

def slice (D : ℕ → Set (Φ → ℚ)) : Box Φ → Set (Φ → ℚ) :=
  fun ⟨n, E, N, ε⟩ => {r | r ∈ D n ∧ (∀ c ∈ E, r c.1 = c.2) ∧
    ∀ c ∈ N, |c.2 - r c.1| ≤ ε}

def part (tag : Cell Φ → Label) (b : Bool) : Reports Φ Φ ℕ where
  ask j p := tag (j, p j) b
  read j := (Reads.get j).map fun x => tag (j, x) b

def region (A : Set (Φ → ℚ)) (p : Φ → ℚ) (E F : Finset Φ) (ε : ℚ) :=
  {r ∈ A | (∀ i ∈ E, r i = p i) ∧ ∀ i ∈ F, |p i - r i| ≤ ε}

theorem cut (D : ℕ → Set (Φ → ℚ)) (n : ℕ) (p : Φ → ℚ) (E F : Finset Φ) (ε : ℚ) :
    ∃ t, slice D t = region (D n) p E F ε := by
  classical
  let key (j : Φ) : Cell Φ := (j, p j)
  refine ⟨(n, E.image key, F.image key, ε), ?_⟩
  ext q
  simp only [slice, region, Set.mem_ofPred, forall_mem_image, key]

theorem region_mem (lim : Approaches u p) (fit : ∀ᶠ r in u, r ∈ G)
    {E : Finset Φ} (ok : ∀ j ∈ E, Fixed u p j) {ε : ℚ} (pos : 0 < ε) (F : Finset Φ) :
    ∀ᶠ r in u, r ∈ region G p E F ε := by
  have agree : ∀ᶠ (r : Φ → ℚ) in u, ∀ i ∈ E, r i = p i :=
    (eventually_all_finset _).mpr ok
  have close : ∀ᶠ (r : Φ → ℚ) in u, ∀ i ∈ F, |p i - r i| ≤ ε :=
    (eventually_all_finset _).mpr fun i _ => approach lim i pos
  exact fit.and (agree.and close)

theorem realize (code : ∀ t, Realizes tag (slice D t)) (n : ℕ) (b : Bool)
    (lim : Approaches u p) (fit : ∀ᶠ r in u, r ∈ D n)
    (J F : Finset Φ) (ε : ℚ) (pos : 0 < ε) :
    ∃ r ∈ D n ∩ (part tag b).agree p J, ∀ j ∈ F, |p j - r j| ≤ ε := by
  classical
  let fixed := J.filter (Fixed u p)
  let move := J.filter (fun i => ¬ Fixed u p i)
  let G := region (D n) p fixed F ε
  have state : ∀ᶠ r in u, r ∈ G :=
    region_mem lim fit (E := fixed) (fun i hi => (mem_filter.mp hi).2) pos F
  have fresh : Flexible G move :=
    flexible lim state fun i hi => (mem_filter.mp hi).2
  obtain ⟨t, eq⟩ := cut D n p fixed F ε
  have yes : Realizes tag G := by unfold G; rw [← eq]; exact code t
  obtain ⟨r, ⟨allowed, same, close⟩, chosen⟩ :=
    yes move fresh b (fun j => tag (j, p j) b)
  refine ⟨r, ⟨allowed, fun j hj => ?_⟩, close⟩
  by_cases fixedHere : Fixed u p j
  · have samej : r j = p j := same j (mem_filter.mpr ⟨hj, fixedHere⟩)
    exact congrArg (fun x => tag (j, x) b) samej
  exact chosen j (mem_filter.mpr ⟨hj, fixedHere⟩)

theorem preserves (code : ∀ t, Realizes tag (slice D t)) (n : ℕ) (b : Bool) :
    (part tag b).closure (D n) = numeric (D n) := by
  refine Set.Subset.antisymm (part tag b).numeric_upper fun p near => ?_
  obtain ⟨v, lim, fit⟩ := price_filter near
  exact neighborhood.mpr (realize code n b lim fit)

end Split

end Game

end Rati.LogicalInduction.Compact
