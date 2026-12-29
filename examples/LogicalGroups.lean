/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEffective
import Rati.LogicalInduction.UniversalGroupTable

/-!
# Reconstructing entire square blocks

A world can assign independent signed payoffs in one block of claims,
from `k²` through `(k+1)² - 1`. The block sizes grow without bound.
Reading one coordinate per day still suffices if each block becomes
visible in a single round.
-/

namespace LogicalGroupsExamples

open Rati.LogicalInduction Universal Groups Finset

def supports : Set (Finset ℕ) := {F | ∃ k, ∀ j ∈ F, j.sqrt = k}

def block (k : ℕ) := Ico (k ^ 2) ((k + 1) ^ 2)

/-- The first round in which the block containing `j` can be published. -/
def deadline (j : ℕ) := (j.sqrt + 1) ^ 2

theorem full : Full supports := fun j => ⟨j.sqrt, by simp⟩

theorem block_spec (k : ℕ) : block k ∈ supports ∧ (block k).card = 2 * k + 1 := by
  refine ⟨⟨k, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨lo, hi⟩ := mem_Ico.mp hj
    have le : k ≤ j.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using lo)
    exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hi)) le
  · rw [block, Nat.card_Ico, show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring]
    exact Nat.add_sub_cancel_left _ _

theorem unbounded : ¬ ∃ K : ℕ, ∀ F ∈ supports, F.card ≤ K := by
  rintro ⟨K, cap⟩
  have h := cap (block K) (block_spec K).1
  rw [(block_spec K).2] at h
  omega

theorem one_round (F : Finset ℕ) (mem : F ∈ supports) : (F.image deadline).card ≤ 1 := by
  obtain ⟨k, same⟩ := mem
  have sub : F.image deadline ⊆ {(k + 1) ^ 2} := by
    rintro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simp [deadline, same j hj]
  simpa using card_le_card sub

theorem late (j : ℕ) : j < deadline j := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)

theorem computable_deadline : Computable deadline := by
  have side := Primrec.succ.comp Primrec.nat_sqrt
  exact ((Primrec.nat_mul.comp side side).of_eq fun j => (pow_two (j.sqrt + 1)).symm).to_comp

theorem grouping : EffectiveGrouping supports :=
  ⟨deadline, computable_deadline, late, 1, one_round⟩

theorem reconstruct :
    (Refresh.coordinates ℚ).Decodes (stream ℚ supports) eval (decode deadline) :=
  Groups.decodes ⟨{0}, full 0⟩ late one_round

/-- Both programs are total on finite transcripts. The decoder tracks
every safe moving target when replies stay within the probe radii. -/
theorem total_scan : Program.Scan (stream ℚ supports) := by
  obtain ⟨ask, publish, impl⟩ := Program.compile computable_deadline late
  have mono : Monotone deadline :=
    fun _ _ h => Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_sqrt h)) 2
  exact ⟨deadline, ask, publish, computable_deadline, mono, late, impl, reconstruct⟩

theorem effective : Program.Effective supports := total_scan.succeeds

/-- On one safe constant target, the same truthful replies yield a safe
tracking reconstruction and an unsafe latest-reply table. -/
theorem same_replies :
    ∃ p : ℕ → ℚ, IsLogicalInductorStream (stream ℚ supports) eval Set.univ (fun _ => p) ∧
      let y := (Refresh.coordinates ℚ).truthful (fun _ => p)
      IsLogicalInductorStream (stream ℚ supports) eval Set.univ (decode deadline y) ∧
      Approaches (stream ℚ supports) eval (fun _ => p) (decode deadline y) ∧
      ¬ IsLogicalInductorStream (stream ℚ supports) eval Set.univ (Refresh.table y) := by
  obtain ⟨p, safe, bad⟩ := table_unsafe ℚ full unbounded
  obtain ⟨copy, tracks⟩ := reconstruct.2 _ safe _ ((Refresh.valid ℚ).accepts _)
  exact ⟨p, safe, copy, tracks, bad⟩

-- A separate timing example. Only claims 1, 2 and 3 receive positive replies.
def replies (n : ℕ) : ℚ := if (Refresh.slot n).sqrt = 1 then 1 / 4 else 0

-- The table shows a partial block. Round 4 publishes all three together on day 25.
#guard [1, 2, 3].map (Refresh.table replies 3) == [1 / 4, 0, 0]
#guard [1, 2, 3].map (decode deadline replies 24) == [0, 0, 0]
#guard [1, 2, 3].map (decode deadline replies 25) == [1 / 4, 1 / 4, 1 / 4]

end LogicalGroupsExamples
