/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.JointStrong
import RatiSLTExamples.SignalTransfer

/-!
# Estimate a representative of the observational equivalence class

Return the fitted pair above a vanishing signal threshold, and (0, 0)
below it. Every finite-energy pair has the same null sets as (0, 0).
Every other pair has an eventually detectable signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryEvidence Filter Set MeasureTheory
open scoped Topology

def admissiblePair (w : ℝ × ℝ) := |w.1| ≤ 1 ∧ 0 ≤ w.2

open Classical in
def representative (w : ℝ × ℝ) :=
  if finiteEnergy w.1 w.2 then ((0, 0) : ℝ × ℝ) else w

def locate (n : ℕ) (m : Code n) :=
  if |(jointDecode n m).1| ≤ radius n then ((0, 0) : ℝ × ℝ) else jointDecode n m

abbrev actions (w : ℝ × ℝ) := streamLaw (path w.1 w.2)

variable {w v : ℝ × ℝ}

theorem representative_class (w : ℝ × ℝ) :
    sameClass (representative w).1 (representative w).2 w.1 w.2 := by
  unfold representative
  split_ifs with h
  · exact Or.inr ⟨Or.inl rfl, h⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem representative_eq_iff :
    representative w = representative v ↔ sameClass w.1 w.2 v.1 v.2 := by
  constructor
  · intro he
    have hw := representative_class w
    rw [he] at hw
    have hv := representative_class v
    rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hv with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact Or.inl ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
    · exact Or.inr ⟨by rwa [← h₁, ← h₂], h₄⟩
    · exact Or.inr ⟨h₂, by rwa [← h₃, ← h₄]⟩
    · exact Or.inr ⟨h₂, h₄⟩
  rintro (⟨hx, hb⟩ | ⟨hw, hv⟩)
  · exact congrArg representative (Prod.ext hx hb)
  simp [representative, hw, hv]

theorem representative_mem (hw : admissiblePair w) : representative w ∈ domain := by
  unfold representative
  split_ifs with h
  · norm_num [domain]
  exact ⟨abs_le.mp hw.1, hw.2, le_of_not_gt (fun he => h (Or.inr he))⟩

private theorem locate_zero {n : ℕ} {m : Code n}
    (he : jointGap n (0, 0) (jointDecode n m) < radius n) :
    dist (locate n m) (0, 0) ≤ radius n := by
  have hh := (le_max_left _ _).trans_lt he
  simp only [zero_sub, abs_neg] at hh
  rw [locate, ite_eq_left hh.le, dist_self]
  exact (abs_nonneg _).trans hh.le

private theorem locate_nonzero (hw : w.1 ≠ 0) :
    ∀ᶠ n in atTop, ∀ m : Code n, jointGap n w (jointDecode n m) < radius n →
      dist (locate n m) w ≤ radius n := by
  have hx := half_pos (abs_pos.mpr hw)
  have ht := logSize_atTop.atTop_mul_const hx
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    Ages.radius_zero.eventually (gt_mem_nhds hx),
    logSize_atTop.eventually (eventually_ge_atTop 4)] with n hn hr hl m he
  let v := jointDecode n m
  have h₁ : |w.1 - v.1| < radius n := (le_max_left _ _).trans_lt he
  have h₂ : logSize n * speedDistance w v < radius n := (le_max_right _ _).trans_lt he
  have hv : |w.1| / 2 < |v.1| := by linarith only [h₁, hr, abs_sub_abs_le_abs_sub w.1 v.1]
  have hs : 1 ≤ logSize n * min |w.1| |v.1| :=
    hn.trans (mul_le_mul_of_nonneg_left (le_min (by linarith only [hx]) hv.le) (by linarith))
  rw [locate, ite_eq_right (not_le.mpr (hr.trans hv)), Prod.dist_eq, Real.dist_eq,
    Real.dist_eq, abs_sub_comm (jointDecode n m).1]
  refine max_le h₁.le (le_trans ?_ h₂.le)
  rw [speedDistance, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) hs

theorem ae_locate (hw : admissiblePair w) :
    ∀ᵐ s ∂actions w, ∀ᶠ n in atTop,
      dist (locate n (pack n (ProbDist.samplePrefix n s))) (representative w) ≤ radius n := by
  let u := representative w
  have hX : IsProbeSample (actions u) (fun i => decay u.2 (i + 1)) u.1 coord :=
    coord_sample (fun i => decay u.2 (i + 1)) u.1
  have hu' : u ∈ domain := representative_mem hw
  have ht := ae_joint_bound hu' hX
  have he : ae (actions u) = ae (actions w) := (representative_class w).ae
  rw [he] at ht
  filter_upwards [ht] with s hs
  by_cases h : finiteEnergy w.1 w.2
  · have hu : u = (0, 0) := by simp [u, representative, h]
    change ∀ᶠ n in atTop, dist _ u ≤ _
    rw [hu] at hs ⊢
    exact hs.mono fun _ hn => locate_zero hn
  have hu : u = w := by simp [u, representative, h]
  have hx : u.1 ≠ 0 := by rw [hu]; exact fun he => h (Or.inl he)
  filter_upwards [hs, locate_nonzero hx] with n hn hr using hr _ hn

end Rati.SLT.DiscountProbe.Ages.SpeedBand
