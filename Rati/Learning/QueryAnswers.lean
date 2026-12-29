/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Learning.QueryMajority

/-! # Reading stable answers in a family of queries

The votes are required to respect every eventual answer. This
property passes to any subfamily of queries, even though the
original error bound is only on the combined transcript.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.BinaryReports
open Filter DominantBlocks

variable {ι κ : Type*} {A : ι → ℕ → Bool} {P : ι → Prop}
  {Z : ℕ → Bool} {z : ℕ → ι} {ε : ℝ}

/-- An affirmative vote recurs along the blocks of some index for this query. -/
def affirmative (z : ℕ → ι) (Z : ℕ → Bool) (i : ι) : Prop :=
  ∃ k, z k = i ∧ ∃ᶠ j in atTop, vote Z k j = true

structure ReadsAnswers (A : ι → ℕ → Bool) (P : ι → Prop) : Prop where
  yes : ∀ i, (∀ᶠ n in atTop, A i n = true) → P i
  no : ∀ i, (∀ᶠ n in atTop, A i n = false) → ¬P i

theorem ReadsAnswers.subfamily (h : ReadsAnswers A P) (f : κ → ι) :
    ReadsAnswers (A ∘ f) (P ∘ f) :=
  ⟨fun i => h.yes (f i), fun i => h.no (f i)⟩

theorem no_affirmative (hf : Fits Z (transcript (schedule z) A) ε) (he : ε < 1 / 2)
    (i : ι) (hh : ∀ᶠ n in atTop, A i n = false) : ¬affirmative z Z i := by
  rintro ⟨k, rfl, hk⟩
  obtain ⟨_, ha, hb⟩ := (hk.and_eventually (vote_eventually hf he hh)).exists
  exact (by decide : true ≠ false) (ha.symm.trans hb)

theorem reads_answers (hz : Function.Surjective z)
    (hf : Fits Z (transcript (schedule z) A) ε) (he : ε < 1 / 2) :
    ReadsAnswers A (affirmative z Z) := by
  refine ⟨fun i hh => ?_, no_affirmative hf he⟩
  obtain ⟨k, rfl⟩ := hz i
  exact ⟨k, rfl, (vote_eventually hf he hh).frequently⟩

end Rati.Learning.BinaryReports
