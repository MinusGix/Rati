/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalProbe
import Rati.LogicalInduction.UniversalDensityDual

/-!
# From exact finite batches on one path to a noisy scan on every path

Fix the list of all questions asked on one reference run, even if the
run chose them adaptively or knew the future. If matching all those
readings on the dates queried would certify agreement with this one
reference, then a fixed schedule of single approximate observations
suffices to identify all safe markets.
-/

namespace Rati.LogicalInduction.Universal.Probe

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {A : Set (Portfolio Φ R)} {probe : Probe Φ R}

/-- On one fixed reference market, exact answers to a finite list of
queries per date rule out every persistently different safe market.
Each list can depend on the entire reference path. -/
def Pins (W : WorldStream World) (eval : World → Φ → R)
    (A : Set (Portfolio Φ R)) (P : Market Φ R) : Prop :=
  ∃ size : ℕ → ℕ, ∃ questions : ∀ i, Fin (size i) → A,
    ∀ Q, IsLogicalInductorStream W eval Set.univ Q →
      (∀ i j, value (P i) (questions i j).val = value (Q i) (questions i j).val) →
      Approaches W eval P Q

/-- Fix the truthful replies to a given policy. Matching just this
run's exact prices reproduces the same admissible transcript. -/
theorem Identifies.pins (identify : probe.Identifies W eval) (valid : probe.Valid)
    (allowed : probe.Uses A) (safe : IsLogicalInductorStream W eval Set.univ P) :
    Pins W eval A P := by
  let y := probe.truthful P
  refine ⟨fun _ => 1, fun i _ => ⟨probe.questions y i, allowed i _⟩, fun Q qsafe pass => ?_⟩
  apply identify P Q safe qsafe y (valid.accepts P)
  intro i
  have h : value (P i) (probe.questions y i) = value (Q i) (probe.questions y i) :=
    pass i 0
  rw [← h]
  exact valid.accepts P i

variable [Archimedean R]

/-- Enumerate all the positions used in the reference run. A failure on
their dictionary would defeat the original exact tests. -/
theorem Pins.determines (h : Pins W eval A P) (available : A.Nonempty)
    (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (bounded : ∀ q ∈ A, BoundedPayoff W eval q) :
    ∃ books : ℕ → Portfolio Φ R, (∀ j, books j ∈ A) ∧ Dictionary.Determines W eval books := by
  obtain ⟨size, questions, certify⟩ := h
  obtain ⟨d, hd⟩ := available
  let pick (i j : ℕ) : A := if hj : j < size i then questions i ⟨j, hj⟩ else ⟨d, hd⟩
  let books (k : ℕ) := (pick (Nat.unpair k).1 (Nat.unpair k).2).val
  let batch (i : ℕ) := (Finset.range (size i)).image (Nat.pair i)
  have mem (k : ℕ) : books k ∈ A := Subtype.property _
  refine ⟨books, mem, ?_⟩
  by_contra missing
  obtain ⟨Q, qsafe, far, pass⟩ := Dictionary.finite_challenge live (fun j => bounded _ (mem j))
    safe missing batch
  apply far
  apply certify Q qsafe
  intro i j
  have eq := pass i (Nat.pair i j.val)
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr j.isLt))
  have chosen : books (Nat.pair i j.val) = (questions i j).val := by
    unfold books
    rw [Nat.unpair_pair]
    simp [pick, j.isLt]
  rwa [chosen] at eq

/-- The two extremes have the same identification power. On the
right, the observer has just one scalar reply with strictly positive
absolute tolerance on each date. -/
theorem pins_iff_scan (available : A.Nonempty) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (bounded : ∀ q ∈ A, BoundedPayoff W eval q) :
    Pins W eval A P ↔ ∃ books : ℕ → Portfolio Φ R,
      (scan books).Uses A ∧ (scan books).Identifies W eval := by
  constructor
  · intro h
    obtain ⟨books, mem, test⟩ := h.determines available live safe bounded
    exact ⟨_, scan_uses mem, scan_identifies live (fun j => bounded _ (mem j)) test⟩
  rintro ⟨books, mem, test⟩
  exact test.pins (scan_valid books) mem safe

/-- In the usual countable or complete setting even the adaptive
identification problem has a criterion on the payoff language alone. -/
theorem exists_iff_dense (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (bounded : ∀ q ∈ A, BoundedPayoff W eval q) :
    (∃ probe : Probe Φ R, probe.Uses A ∧ probe.Valid ∧ probe.Identifies W eval) ↔
      ∃ books : ℕ → Portfolio Φ R, (∀ j, books j ∈ A) ∧ Dictionary.Dense W eval books := by
  rw [exists_iff live safe bounded]
  exact exists_congr fun _ => and_congr_right fun _ => Dictionary.determines_iff access live safe

end Rati.LogicalInduction.Universal.Probe
