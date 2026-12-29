/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MixtureSubspace

/-!
# A cube in any finite family of mixture directions

The same parameterization works for every affine observable at
once. Its slope is positive and independent of the observable.
-/

noncomputable section
namespace Rati.Learning.Experiments.Mixtures
open Filter Set
open scoped Topology

variable {Θ I : Type*} [TopologicalSpace Θ] {M : Mixtures Θ}

private theorem finite_cube (M : Mixtures Θ) (o : Θ) (a : I → Θ) (s : Finset I) :
    ∃ C : (I → ℝ) → Θ, Continuous C ∧ ∃ r : ℝ, 0 < r ∧
      ∀ u : M.Test, ∀ x : I → ℝ, (∀ j, |x j| ≤ 2) →
        u.val (C x) - u.val (C 0) = r * ∑ j ∈ s, x j * (u.val (a j) - u.val o) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => o, continuous_const, 1, one_pos, fun _ _ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hc, r, hr, h⟩ := ih
    let p (x : I → ℝ) := (2 + x i) / 4
    let t := 4 * r / (1 + 4 * r)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨by unfold t; positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left one_pos.le)⟩
    have hp (x : I → ℝ) (hx : |x i| ≤ 2) : p x ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      unfold p
      constructor <;> linarith
    let P (x) := M.mix o (a i) (p x)
    have cp : Continuous P := (M.line _ _).comp (by unfold p; fun_prop)
    refine ⟨fun x => M.mix (C x) (P x) t,
      M.continuous.comp (hc.prodMk (cp.prodMk continuous_const)), r / (1 + 4 * r),
      by positivity, fun u x hx => ?_⟩
    have h0 : |(0 : I → ℝ) i| ≤ 2 := by simp
    rw [u.property _ _ _ ht, u.property _ _ _ ht, add_sub_add_comm, ← mul_sub, h u x hx,
      Finset.sum_insert hi]
    unfold P
    rw [u.property _ _ _ (hp x (hx i)), u.property _ _ _ (hp 0 h0)]
    simp only [p, Pi.zero_apply, t]
    field_simp
    ring

variable [Fintype I]

structure Cube (M : Mixtures Θ) (o : Θ) (a : I → Θ) where
  map : (I → ℝ) → Θ
  continuous : Continuous map
  r : ℝ
  pos : 0 < r
  slope : ∀ u : M.Test, ∀ x : I → ℝ, ‖x‖ ≤ 2 →
    u.val (map x) - u.val (map 0) = r * ∑ j, x j * (u.val (a j) - u.val o)

def cube (M : Mixtures Θ) (o : Θ) (a : I → Θ) : M.Cube o a :=
  Classical.choice (by
    obtain ⟨C, hc, r, hr, h⟩ := finite_cube M o a Finset.univ
    exact ⟨C, hc, r, hr, fun u x hx => h u x fun j => (norm_le_pi_norm x j).trans hx⟩)

variable {o : Θ} {a : I → Θ}

theorem Cube.shift (C : M.Cube o a) (u : M.Test) {x v : I → ℝ} (hx : ‖x‖ < 1)
    (hv : ‖v‖ = 1) :
    u.val (C.map (x + v)) - u.val (C.map x) =
      C.r * ∑ j, v j * (u.val (a j) - u.val o) := by
  have hs : ‖x + v‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  rw [← sub_sub_sub_cancel_right _ _ (u.val (C.map 0)), C.slope _ _ hs,
    C.slope _ _ (by linarith), ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_mul, add_sub_cancel_left]

theorem Cube.read (C : M.Cube o a) {x : I → ℝ} (hx : ‖x‖ ≤ 2) :
    M.read (C.map x) - M.read (C.map 0) =
      C.r • ∑ j, x j • (M.read (a j) - M.read o) := by
  funext u
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  exact C.slope u x hx

end Rati.Learning.Experiments.Mixtures
