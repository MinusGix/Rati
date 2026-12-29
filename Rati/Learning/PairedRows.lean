/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Reconstruction

/-!
# Fitting two rows while keeping their mean fixed

Clip two signed rows about the same center. One of the clipped rows
has enough mass to normalize down. Its reflection about the center
then gives a second probability law with a complementary bound.
-/

noncomputable section
namespace Rati.Learning.Channel.PairedRows
open Set

variable {Y : Type*} [Fintype Y]

theorem normalized_below (u : Y → ℝ) (h : ∀ y, 0 ≤ u y) (p : 1 ≤ ∑ y, u y) :
    ∃ g : ProbDist Y ℝ, ∀ y, g y ≤ u y := by
  refine ⟨ProbDist.ofNonnegWeights u h (zero_lt_one.trans_le p), fun y => ?_⟩
  exact div_le_self (h y) p

theorem clipped_sum (a b c : ℝ) (hc : 0 ≤ c) (h : a + b = c) :
    c ≤ min c (max a 0) + min c (max b 0) := by
  rcases le_total c a with e | e
  · rw [min_eq_left (e.trans (le_max_left _ _))]
    exact le_add_of_nonneg_right (le_min hc (le_max_right _ _))
  rcases le_total c b with f | f
  · rw [min_eq_left (f.trans (le_max_left _ _))]
    exact le_add_of_nonneg_left (le_min hc (le_max_right _ _))
  exact h.ge.trans (add_le_add (le_min e (le_max_left _ _)) (le_min f (le_max_left _ _)))

/-- A randomized decoder with a prescribed output law on a fair input.
One output row is pointwise bounded by the positive part of its
signed target. Its partner is determined by the common mean. -/
theorem split (H : ProbDist Y ℝ) (u : Bool → Y → ℝ)
    (e : ∀ y, u true y + u false y = 2 * H y) :
    ∃ (G : Channel Bool Y ℝ) (b : Bool),
      (∀ y, G true y + G false y = 2 * H y) ∧
      ∀ y, G b y ≤ max (u b y) 0 := by
  let w := fun i y => min (2 * H y) (max (u i y) 0)
  have l : ∃ b, 1 ≤ ∑ y, w b y := by
    have a : (∑ y, 2 * H y) ≤ ∑ y, (w true y + w false y) :=
      Finset.sum_le_sum fun y _ => clipped_sum _ _ _ (mul_nonneg zero_le_two (H.nonneg y)) (e y)
    rw [← Finset.mul_sum, H.sum_eq_one, Finset.sum_add_distrib] at a
    by_cases b : 1 ≤ ∑ y, w true y
    · exact ⟨true, b⟩
    exact ⟨false, by linarith⟩
  obtain ⟨b, hb⟩ := l
  obtain ⟨g, hg⟩ := normalized_below (w b)
    (fun y => le_min (mul_nonneg zero_le_two (H.nonneg y)) (le_max_right _ _)) hb
  let k : ProbDist Y ℝ :=
    ⟨fun y => 2 * H y - g y,
     fun y => sub_nonneg.mpr ((hg y).trans (min_le_left _ _)), by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, H.sum_eq_one, g.sum_eq_one]
      norm_num⟩
  refine ⟨⟨fun i => if i = b then g else k⟩, b, fun y => ?_, fun y => ?_⟩
  · cases b <;> simp [k]
  · simp only [↓reduceIte]
    exact (hg y).trans (min_le_right _ _)

end Rati.Learning.Channel.PairedRows
