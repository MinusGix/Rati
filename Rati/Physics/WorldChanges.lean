/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.SelfCalibration
public import Mathlib.InformationTheory.Hamming

/-!
# Self-calibration without a designated stable landmark

The old and current scenes have the same named binary features. The
allowed counts of genuine physical changes need not be an interval.
-/

@[expose] public section

namespace Rati.Physics.Calibration

open Finset

variable {I : Type} [Fintype I]

theorem opposite_dist (x y : Pattern I) :
    hammingDist x y + hammingDist (interpret true x) y = Fintype.card I := by
  have eq : (fun i => interpret true x i ≠ y i) = (fun i => ¬ x i ≠ y i) := by
    funext i
    unfold interpret
    cases x i <;> cases y i <;> simp
  unfold hammingDist
  simp only [eq]
  exact card_filter_add_card_filter_not _

theorem at_distance (x : Pattern I) {k : ℕ} (h : k ≤ Fintype.card I) :
    ∃ y, hammingDist x y = k := by
  classical
  obtain ⟨S, _, size⟩ := exists_subset_card_eq (s := univ) h
  refine ⟨fun i => if i ∈ S then !(x i) else x i, ?_⟩
  rw [hammingDist, ← size]
  congr 1
  ext i
  by_cases hi : i ∈ S <;> cases x i <;> simp [hi]

variable (I) (K : ℕ → Prop) (can : ∃ k, K k ∧ k ≤ Fintype.card I)

/-- K says how many features could have changed. Their locations are free. -/
def changes : Trace (Pattern I) (Pattern I) where
  possible x y := K (hammingDist x y)
  total x := by
    obtain ⟨_, hk, fit⟩ := can
    obtain ⟨y, eq⟩ := at_distance x fit
    exact ⟨y, eq.symm ▸ hk⟩

/-- Compare using today's convention. Under drift precisely the remaining
features must have changed. -/
theorem permits_changes (raw : Pattern I) (now : Bool) (y : Pattern I) (d : Bool) :
    Permits (changes I K can) raw now y d ↔
      K (if d then Fintype.card I - hammingDist (interpret now raw) y
        else hammingDist (interpret now raw) y) := by
  rw [permits_iff]
  change K (hammingDist (interpret (d ^^ now) raw) y) ↔ _
  cases d
  · simp
  · have eq : interpret (true ^^ now) raw = interpret true (interpret now raw) := by
      funext i
      cases now <;> simp [interpret]
    rw [eq, ← opposite_dist (interpret now raw) y, Nat.add_sub_cancel_left]
    rfl

/-- A per-record test. The pair lists the viability of the stable and
flipped readings in that order, including ambiguous and impossible records. -/
def check [DecidablePred K] (raw : Pattern I) (now : Bool) (y : Pattern I) : Bool × Bool :=
  let m := hammingDist (interpret now raw) y
  (decide (K m), decide (K (Fintype.card I - m)))

theorem check_spec [DecidablePred K] (raw : Pattern I) (now : Bool) (y : Pattern I) :
    ((check I K raw now y).1 = true ↔ Permits (changes I K can) raw now y false) ∧
    ((check I K raw now y).2 = true ↔ Permits (changes I K can) raw now y true) := by
  simp [permits_changes, check]

/-- Uniform diagnosis is possible precisely when no two allowed counts
sum to the scene size. The two counts may coincide. -/
theorem changes_iff :
    Calibrates (changes I K can) id ↔ ∀ k l, K k → K l → k + l ≠ Fintype.card I := by
  rw [full_iff]
  constructor
  · intro ok k l hk hl size
    let x : Pattern I := fun _ => false
    obtain ⟨y, eq⟩ := at_distance x (show k ≤ Fintype.card I by omega)
    have other : hammingDist (interpret true x) y = l := by
      have := opposite_dist x y
      omega
    apply ok x
    exact ⟨y, show K (hammingDist x y) by rwa [eq],
      show K (hammingDist (interpret true x) y) by rwa [other]⟩
  · rintro sep x ⟨y, a, b⟩
    exact sep _ _ a b (opposite_dist x y)

def atMost (k : ℕ) : Trace (Pattern I) (Pattern I) :=
  changes I (· ≤ k) ⟨0, Nat.zero_le _, Nat.zero_le _⟩

def exactly (k : ℕ) (fit : k ≤ Fintype.card I) : Trace (Pattern I) (Pattern I) :=
  changes I (· = k) ⟨k, rfl, fit⟩

theorem exactly_iff (k : ℕ) (fit : k ≤ Fintype.card I) :
    Calibrates (exactly I k fit) id ↔ 2 * k ≠ Fintype.card I := by
  rw [exactly, changes_iff]
  simp [two_mul]

theorem atMost_iff (k : ℕ) :
    Calibrates (atMost I k) id ↔ 2 * k < Fintype.card I := by
  rw [atMost, changes_iff]
  constructor
  · intro ok
    by_contra! small
    exact ok (min k (Fintype.card I)) (Fintype.card I - k) (by omega) (by omega) (by omega)
  · intros
    omega

/-- Executable detector under the sparse-change promise. -/
def majority (k : ℕ) (raw : Pattern I) (now : Bool) (y : Pattern I) : Bool :=
  decide (k < hammingDist (interpret now raw) y)

theorem majority_correct {k : ℕ} (enough : 2 * k < Fintype.card I)
    (raw : Pattern I) (old now : Bool) (y : Pattern I)
    (ok : (atMost I k).possible (interpret old raw) y) :
    majority I k raw now y = (old ^^ now) := by
  have eq := (permits_changes I (· ≤ k) ⟨0, Nat.zero_le _, Nat.zero_le _⟩
    raw now y (old ^^ now)).mp ⟨old, rfl, ok⟩
  unfold majority
  cases e : old ^^ now <;> simp [e] at eq ⊢ <;> omega

end Rati.Physics.Calibration
