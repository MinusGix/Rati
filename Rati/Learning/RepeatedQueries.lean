/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Learning.QuerySchedule
public import Rati.Learning.BinaryReports

/-! # Separating streams with a single eventual disagreement

At time n only the answer to query S n is recorded. If two tables
eventually disagree in one row, their recorded streams disagree
on almost all positions of arbitrarily long prefixes.
-/

@[expose] public section
noncomputable section

namespace Rati.Learning
open Set Filter
open scoped Topology

variable {ι : Type*} {S : ℕ → ι} {i : ι} {m n : ℕ} {ε : ℝ}

namespace BinaryReports
variable {A B : ι → ℕ → Bool} {Z : ℕ → Bool} {p q : ℝ}

def transcript (S : ℕ → ι) (A : ι → ℕ → Bool) (n : ℕ) := A (S n) n

/-- No stabilization rate is required, even at the single separating query. -/
theorem frequent_errors (hs : DominantBlocks S) (hh : ∀ᶠ n in atTop, A i n ≠ B i n)
    (hε : ε < 1) :
    ∃ᶠ n in atTop, ε * n < errors (transcript S A) (transcript S B) n := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp hh
  refine frequently_atTop.mpr fun M => ?_
  obtain ⟨a, b, ha, hab, hsmall, he⟩ := hs i _ (sub_pos.mpr hε) (max M N)
  refine ⟨b, (le_max_left _ _).trans (ha.trans hab.le), ?_⟩
  have hd : ∀ j ∈ Ico a b, transcript S A j ≠ transcript S B j := by
    intro j hj
    rw [transcript, transcript, he j hj]
    exact hn j ((le_max_right _ _).trans (ha.trans hj.1))
  linarith only [hsmall, errors_block hab.le hd]

theorem agreement (hs : DominantBlocks S)
    (ha : Fits Z (transcript S A) p) (hb : Fits Z (transcript S B) q)
    (hp : p + q < 1) (i : ι) : ∃ᶠ n in atTop, A i n = B i n := by
  obtain ⟨ε, h₁, h₂⟩ := exists_between hp
  intro hn
  have hd := frequent_errors (A := A) (B := B) (i := i) hs hn h₂
  exact hd ((ha.combined hb h₁).mono fun _ hh => hh.not_gt)

theorem unique_below_half (hs : DominantBlocks S)
    (ha : Fits Z (transcript S A) p) (hb : Fits Z (transcript S B) p)
    (hp : p < 1 / 2) (i : ι) : ∃ᶠ n in atTop, A i n = B i n :=
  agreement hs ha hb (by linarith only [hp]) i

end BinaryReports
end Rati.Learning
