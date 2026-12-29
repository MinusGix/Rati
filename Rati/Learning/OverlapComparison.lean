/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.JointOverlap
import Rati.Learning.Simulation

/-!
# How postprocessing and simulation change joint overlap

Total variation controls the mass of each selected state which can
be lost on postprocessing. The bound uses the size of the group and
is independent of the observation alphabets.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ Y Z : Type} [Fintype Y] [Fintype Z]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {S : Finset Θ}

theorem post (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) (S : Finset Θ) :
    mass K S ≤ mass (G.comp K) S := by
  by_cases h : S.Nonempty
  · have e (y : Y) : ∑ z, floorMass K S y * G y z = floorMass K S y := by
      rw [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
    unfold mass
    rw [show (∑ y, floorMass K S y) = ∑ y, ∑ z, floorMass K S y * G y z from
      Finset.sum_congr rfl fun y _ => (e y).symm]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro z _
    obtain ⟨i, k, l⟩ := at_min (G.comp K) (y := z) h
    rw [l, comp_apply]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (floor_le K k _) ((G y).nonneg z)
  simp [mass, floorMass, h]

theorem change (A B : Channel Θ Y ℝ) (S : Finset Θ) :
    mass A S ≤ mass B S + ∑ i ∈ S, tvDist (A i) (B i) := by
  by_cases h : S.Nonempty
  · simp_rw [tvDist_eq_sum_max]
    rw [Finset.sum_comm (s := S), mass, mass, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    obtain ⟨i, k, e⟩ := at_min B (y := y) h
    have l := Finset.single_le_sum (f := fun i => max (A i y - B i y) 0)
      (fun j _ => le_max_right _ _) k
    linarith only [e, floor_le A k y, (le_max_left _ _).trans l]
  simp [Finset.not_nonempty_iff_eq_empty.mp h, mass, floorMass]

theorem compare {ε : ℝ} (h : K.Simulates L ε) (S : Finset Θ) :
    mass K S ≤ mass L S + S.card * ε := by
  obtain ⟨G, g⟩ := h
  refine (post K G S).trans ((change (G.comp K) L S).trans ?_)
  apply add_le_add_right
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => (tvDist_symm _ _).trans_le (g i)

end Rati.Learning.Channel.JointOverlap
