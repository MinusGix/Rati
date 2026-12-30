/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadQuerySafe
import Rati.LogicalInduction.EffectiveSpreadDenominator
import Rati.LogicalInduction.EffectiveDenseDenominator

/-!
# One more stopping obligation for a pair of readers

A question asks whether the denominator equals a given natural number.
Truthful tapes have exactly one positive answer. If either procedure
must also finish when every answer is negative, a common market can
protect against even the joint procedures. Otherwise two separate
procedures suffice to defeat every market.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Query

open Adaptive

variable {ι κ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {f : ι → ℚ → Bool} {g : κ → ℚ → Bool} {A : Set (ι → Bool)} {B : Set (κ → Bool)}
  {claim : ℕ → Φ} {v : World}

open Reader

def Separate (W : WorldStream World) (eval : World → Φ → ℚ)
    (f : ι → ℚ → Bool) (g : κ → ℚ → Bool) (claim : ℕ → Φ)
    (A : Set (ι → Bool)) (B : Set (κ → Bool)) : Prop :=
  ∀ (l : (ι → Bool) → Policy (Option Φ)) (r : (κ → Bool) → Policy (Option Φ)),
    Dialogue.Finishes A l → Dialogue.Finishes B r →
    ∃ P : Market (Option Φ) ℚ, UnitPrices P ∧
      ¬ ExploitsStream (worlds W) (pay eval) P (read (answers f) (fun _ => none) l P) ∧
      ¬ ExploitsStream (worlds W) (pay eval) P
        (read (answers g) (fun n => some (claim n)) r P)

theorem Protects.separate (can : Protects W eval f g claim A B) :
    Separate W eval f g claim A B := by
  intro l r left right
  let a := fun p : (ι → Bool) × (κ → Bool) => l p.1
  let b := fun p : (ι → Bool) × (κ → Bool) => r p.2
  obtain ⟨P, unit, safe⟩ := can {a, b} ((Set.countable_singleton b).insert a) (by
    rintro _ (rfl | mem) n h x hx y hy
    · obtain ⟨S, agree⟩ := left n h x hx
      exact ⟨S, ∅, fun t ht _ _ hit _ => agree t ht hit⟩
    rw [Set.mem_singleton_iff.mp mem]
    obtain ⟨T, agree⟩ := right n h y hy
    exact ⟨∅, T, fun _ _ t ht _ hit => agree t ht hit⟩)
  exact ⟨P, unit, safe _ ⟨a, .inl rfl, rfl⟩, safe _ ⟨b, .inr rfl, rfl⟩⟩

namespace Denominator

def test (m : ℕ) (x : ℚ) := decide (x.den = m)

def silent : ℕ → Bool := fun _ => false

variable {S T : Set (ℕ → Bool)}

theorem room (allowed : silent ∈ S) : Room test S := by
  refine ⟨0, 1, le_rfl, zero_lt_one, le_rfl, silent, allowed, fun F l u _ lt _ => ?_⟩
  obtain ⟨d, ld, du, large⟩ := DensePolicy.Denominator.dense lt (F.sup id)
  exact ⟨d, ld, du, fun m hm => decide_eq_false ((Finset.le_sup (f := id) hm).trans_lt large).ne'⟩

open Classical in
/-- Search in order, returning zero by convention on the impossible silent tape. -/
noncomputable def first (a : ℕ → Bool) : ℕ :=
  if h : ∃ m, a m = true then Nat.find h else 0

theorem first_true (x : ℚ) : first (answers test x) = x.den := by
  have hit : ∃ m, answers test x m = true := ⟨x.den, decide_eq_true rfl⟩
  rw [first, dite_eq_left hit]
  exact (of_decide_eq_true (p := x.den = Nat.find hit) (Nat.find_spec hit)).symm

theorem finishes (no : silent ∉ S) (r : ℕ → Policy Φ) : Dialogue.Finishes S (r ∘ first) := by
  intro n h a ha
  have yes : ∃ m, a m = true := by
    by_contra! bad
    have eq : a = silent := funext fun i => Bool.eq_false_iff.mpr (bad i)
    exact no (eq ▸ ha)
  refine ⟨Finset.range (Nat.find yes + 1), fun b _ agree => ?_⟩
  have hit : ∃ m, b m = true := ⟨Nat.find yes, (agree _ (Finset.mem_range.mpr
    (Nat.lt_succ_self _))).trans (Nat.find_spec yes)⟩
  have le : Nat.find hit ≤ Nat.find yes :=
    Nat.find_min' hit ((agree _ (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans
      (Nat.find_spec yes))
  have eq : Nat.find hit = Nat.find yes := le_antisymm le (Nat.find_min' yes
    ((agree _ (Finset.mem_range.mpr (Nat.lt_succ_of_le le))).symm.trans (Nat.find_spec hit)))
  simp only [Function.comp_apply, first, dite_eq_left hit, dite_eq_left yes, eq]

theorem read_first (j : ℕ → Option Φ) (r : ℕ → Policy (Option Φ))
    (P : Market (Option Φ) ℚ) :
    read (answers test) j (r ∘ first) P = read Rat.den j r P := by
  funext n
  simp only [read, Function.comp_apply, first_true]

variable (cap : BoundedLoss W eval claim)
  (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
  (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
  (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
  (subS : Dialogue.truthful test ⊆ S) (subT : Dialogue.truthful test ⊆ T)

include cap unit zero

theorem necessary (can : Separate W eval test test claim S T) : silent ∈ S ∨ silent ∈ T := by
  by_contra! neither
  let r := Ramp.policy claim
  obtain ⟨P, prices, left, right⟩ := can _ _ (finishes neither.1 r) (finishes neither.2 r)
  rw [read_first] at left right
  exact (Ramp.denominators cap unit zero P prices).2.2.elim left right

include live top subS subT

theorem protects_iff : Protects W eval test test claim S T ↔ silent ∈ S ∨ silent ∈ T :=
  ⟨fun can => necessary cap unit zero can.separate,
    fun either => protects_of_room cap unit live top subS subT (either.imp room room)⟩

theorem separate_iff : Separate W eval test test claim S T ↔ silent ∈ S ∨ silent ∈ T :=
  ⟨necessary cap unit zero, fun either =>
    ((protects_iff cap unit zero live top subS subT).mpr either).separate⟩

omit cap unit zero live top subS subT in
theorem impossible : silent ∉ Dialogue.truthful test := by
  rintro ⟨x, _, eq⟩
  have same := congrFun eq x.den
  simp [answers, test, silent] at same

end Denominator

end Rati.LogicalInduction.Universal.Effective.Spread.Query
