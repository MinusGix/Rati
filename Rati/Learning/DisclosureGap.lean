/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SilentRegret

/-!
# Exact deficiency of a binary disclosure against any finite experiment
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math

variable {Z : Type*} [Fintype Z] [Nonempty Z] (s : Bool → ℝ)
  (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1)

/-- A single binary decision test is sufficient even at positive
tolerance, and even when the target has many possible outputs. -/
theorem simulates_from_disclosure (K : Channel Bool Z ℝ) {ε : ℝ} (e : 0 ≤ ε) :
    (disclosure s hs).Simulates K ε ↔
      s false * s true ≤ overlap s K + ε * (s false + s true) := by
  refine ⟨necessary_overlap s hs K,fun h => ?_⟩
  rcases (mul_nonneg (hs false).1 (hs true).1).eq_or_lt with a|a
  · have t : (disclosure s hs).BlackwellDominates K := by
      rw [binary_disclosure_iff,← a]
      refine Finset.sum_nonneg fun z _ => le_min ?_ ?_
      · exact mul_nonneg (hs true).1 ((K false).nonneg z)
      exact mul_nonneg (hs false).1 ((K true).nonneg z)
    obtain ⟨G,r⟩ := simulates_zero.mpr t
    exact ⟨G,fun x => (r x).trans e⟩
  exact (simulates_iff e).mpr fun u => Regret.simulate u s hs K a e h

/-- The exact simulation loss is the positive part of the
improvement in one weighted binary guessing problem. -/
theorem deficiency_from_disclosure (K : Channel Bool Z ℝ) :
    (disclosure s hs).deficiency K =
      max 0 ((s false * s true - overlap s K) / (s false + s true)) := by
  rcases (add_nonneg (hs false).1 (hs true).1).eq_or_lt with r|r
  · have z : s false = 0 := by linarith only [r,(hs false).1,(hs true).1]
    have k := simulates_from_disclosure s hs K (ε := 0) le_rfl
    rw [← r,div_zero,max_self,deficiency_zero,← simulates_zero,k,z,zero_mul,zero_mul,add_zero]
    exact Finset.sum_nonneg fun y _ =>
      le_min (mul_nonneg (hs true).1 ((K false).nonneg _))
        (mul_nonneg (hs false).1 ((K true).nonneg _))
  have f := (simulates_from_disclosure s hs K (ε := _) (le_max_left 0
    ((s false * s true - overlap s K) / (s false + s true))))
  apply le_antisymm
  · rw [← simulates_iff_deficiency,f,← sub_le_iff_le_add',← div_le_iff₀ r]
    exact le_max_right _ _
  rw [max_le_iff,div_le_iff₀ r,sub_le_iff_le_add']
  exact ⟨deficiency_nonneg,(simulates_from_disclosure s hs K deficiency_nonneg).mp
    (best_simulation _ _).1⟩

theorem disclosure_deficiency (t : Bool → ℝ) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1) :
    (disclosure s hs).deficiency (disclosure t ht) =
      max 0 ((s false * s true - min (s true * t false) (s false * t true)) /
        (s false + s true)) := by
  rw [deficiency_from_disclosure,overlap_disclosure s t ht (fun x => (hs x).1)]

/-- The amount lost relative to perfect information is exactly the
binary uncertainty functional from the coordinate-sampling theory. -/
theorem deficiency_perfect :
    (disclosure s hs).deficiency (Channel.id (Θ := Bool)) = Coordinate.uncertainty s := by
  rw [deficiency_from_disclosure]
  have e : overlap s (Channel.id (Θ := Bool)) = 0 := by
    simp [overlap,Channel.id,(hs false).1,(hs true).1]
  rw [e,sub_zero]
  exact max_eq_right (Coordinate.uncertainty_nonneg (fun x => (hs x).1))

end Rati.Learning.Channel
