/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PrefixEvent

/-!
# Confidence sequences for arbitrary answer spaces

Coverage of the truth is simultaneous over all sample sizes. A short
report is required to be nonempty, so an empty set never earns credit.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*} {n m : ℕ}

/-- A report can narrow the answer down to at most `m` possibilities. -/
def Short (m : ℕ) (s : Set A) : Prop :=
  s.Nonempty ∧ ∃ t : Finset A, t.card ≤ m ∧ s ⊆ ↑t

theorem Short.mono {s : Set A} (h : Short m s) (hl : m ≤ n) : Short n s := by
  obtain ⟨hs,t,hc,h⟩ := h
  exact ⟨hs,t,hc.trans hl,h⟩

theorem short_one {s : Set A} : Short 1 s ↔ ∃ a, s = {a} := by
  constructor
  · rintro ⟨⟨a,ha⟩,t,hc,h⟩
    exact ⟨a,Subset.antisymm (fun b hb => Finset.card_le_one.mp hc
      b (h hb) a (h ha)) (singleton_subset_iff.mpr ha)⟩
  rintro ⟨a,rfl⟩
  exact ⟨singleton_nonempty _,{a},by simp,by simp⟩

/-- Each set depends only on the observations so far. -/
abbrev Regions (E A : Type*) := Reports E (Set A)

namespace Regions

variable (C : Regions E A)

def excludes (a : A) : PrefixEvent E := fun n w => a ∉ C n w

def narrows (m : ℕ) : PrefixEvent E := fun n w => Short m (C n w)

/-- Probability of ever producing a nonempty list of size at most `m`. -/
def resolution [Fintype E] [MeasurableSpace E] (p : ProbDist E ℝ) (m : ℕ) :=
  p.stream.real (C.narrows m).ever

open Classical in
/-- Once the report is short, at least `|s| - m` answers from any
specified finite set have been ruled out at least once. -/
theorem excluded_count (s : Finset A) (w : Fin n → E)
    (h : (C.narrows m).byTime n w) :
    s.card - m ≤ (s.filter fun a => (C.excludes a).byTime n w).card := by
  obtain ⟨j,hj,_,t,ht,hsub⟩ := h
  refine (Nat.sub_le_sub_left ht _).trans ((Finset.le_card_sdiff t s).trans
    (Finset.card_le_card ?_))
  intro a ha
  obtain ⟨ha,ht⟩ := Finset.mem_sdiff.mp ha
  exact Finset.mem_filter.mpr ⟨ha,j,hj,fun hin => ht (hsub hin)⟩

theorem excluded_chance [Fintype E] (p : ProbDist E ℝ) (s : Finset A)
    (n m : ℕ) (hm : m ≤ s.card) :
    ((s.card : ℝ) - m) * (p.iid n).chance ((C.narrows m).byTime n) ≤
      ∑ a ∈ s, (p.iid n).chance ((C.excludes a).byTime n) := by
  classical
  unfold ProbDist.chance
  rw [← ProbDist.expect_const_mul]
  unfold ProbDist.expect
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_le_sum
  intro w _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ ((p.iid n).nonneg w)
  rw [Finset.sum_boole]
  dsimp only
  split
  · rename_i h
    rw [mul_one,← Nat.cast_sub hm]
    exact Nat.cast_le.mpr (C.excluded_count s w h)
  rw [mul_zero]
  exact Nat.cast_nonneg _

end Regions

/-- With probability at least `1 - δ`, the true answer belongs to every
report on the same stream, simultaneously. -/
def Confidence [Fintype E] [MeasurableSpace E] (K : Channel Θ E ℝ) (f : Θ → A)
    (C : Regions E A) (δ : ℝ) : Prop :=
  ∀ θ, (K θ).stream.real (C.excludes (f θ)).ever ≤ δ

/-- A data-dependent choice of time cannot increase the error past the
simultaneous bound. Even for arbitrary selectors the outer measure obeys it. -/
theorem Confidence.selected [Fintype E] [MeasurableSpace E]
    {K : Channel Θ E ℝ} {f : Θ → A} {C : Regions E A} {δ : ℝ}
    (h : Confidence K f C δ) (θ : Θ) (τ : (ℕ → E) → ℕ) :
    (K θ).stream.real {x | f θ ∉ C (τ x) (samplePrefix (τ x) x)} ≤ δ := by
  apply le_trans _ (h θ)
  exact measureReal_mono fun x hx => ⟨τ x,hx⟩

end Rati.Learning.Classification
