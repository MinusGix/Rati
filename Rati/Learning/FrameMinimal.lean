/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FrameContinuity

/-!
# Minimality and uniqueness of the number of coordinates

A list of affine tests sufficing to answer the decision can
include redundant information. It admits a frame of no greater
size, and all frames have the same size.
-/

noncomputable section
namespace Rati.Learning.Experiments.Mixtures
open Filter Set
open scoped Topology

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {M : Mixtures Θ} {F : Θ → D} {x y : Θ}
    {d k : ℕ} {o : Θ} {a : Fin d → Θ} {v : Θ → Fin d → ℝ}
    {I : Type*} {g : I → M.Test}

/-- The decision factors through the list of tests. -/
def Determines (g : I → M.Test) (F : Θ → D) : Prop :=
  ∀ x y, (∀ j, (g j).val x = (g j).val y) → F x = F y

omit [MetricSpace D] in
theorem Determines.same (h : Determines g F) (e : ∀ j, (g j).val x = (g j).val y) :
    M.Same F x y := by
  intro z t ht
  apply h
  intro j
  rw [(g j).property _ _ _ ht, (g j).property _ _ _ ht, e]

omit [MetricSpace D] in
theorem Determines.respects (h : Determines g F) : M.Respects F :=
  fun x y e => h x y fun j => congrFun e (g j)

open Metric

theorem Determines.frame [Fintype I] [Nonempty Θ] (h : Determines g F)
    (hf : Continuous F) (o : Θ) : ∃ d ≤ Fintype.card I,
      ∃ (a : Fin d → Θ) (v : Θ → Fin d → ℝ), M.Frame F o a v := by
  let f (x) := value h.respects hf x - value h.respects hf o
  have hb (a : Fin (Fintype.card I + 1) → Θ) : ¬ LinearIndependent ℝ (fun i => f (a i)) := by
    intro hi
    let C := M.cube o a
    obtain ⟨w, hw, he⟩ := C.hidden g (by simp)
    apply C.distinct h.respects hf hi hw
    simpa only [zero_add] using h.same (he 0 (mem_ball_self one_pos))
  obtain ⟨d, hd, a, hi, hs⟩ := finite_basis f hb
  exact ⟨d, hd, a, frame_of_span h.respects hf hi hs⟩

namespace Frame

theorem determines (h : M.Frame F o a v) :
    Determines (fun j => (⟨_, h.test j⟩ : M.Test)) F :=
  fun x y e => ((h.same x y).mp (funext e)).eq

theorem distinct (h : M.Frame F o a v) (C : M.Cube o a)
    {w : Fin d → ℝ} (hw : ‖w‖ = 1) : ¬ M.Same F (C.map 0) (C.map w) := by
  intro e
  have he := h.realize C (w := w) (by rw [hw]; norm_num)
  rw [(h.same _ _).mpr e, sub_self] at he
  exact smul_ne_zero C.pos.ne' (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)) he.symm

theorem minimal [Fintype I] (h : M.Frame F o a v) (hg : Determines g F) :
    d ≤ Fintype.card I := by
  by_contra! ht
  let C := M.cube o a
  obtain ⟨w, hw, he⟩ := C.hidden g (by simpa only [Fintype.card_fin] using ht)
  apply h.distinct C hw
  simpa only [zero_add] using hg.same (he 0 (mem_ball_self one_pos))

theorem size (h : M.Frame F o a v) {p : Θ} {b : Fin k → Θ} {u : Θ → Fin k → ℝ}
    (e : M.Frame F p b u) : d = k := by
  apply le_antisymm
  · simpa using h.minimal e.determines
  simpa using e.minimal h.determines

/-- The dimension lower bound applies even to moving questions
and to consistency at each fixed parameter separately. -/
theorem necessary {A J : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (J i)]
    {P : Sequence Θ A} {R : Rule A D} {u : ∀ i, J i → M.Test}
    (h : M.Frame F o a v) (hp : Observes P u) (hc : Consistent P F R) :
    ∀ᶠ i in atTop, d ≤ Fintype.card (J i) := by
  by_contra! hs
  let C := M.cube o a
  obtain ⟨w, hw, he⟩ := C.obstruction hp hc h.target (by simpa using hs)
  exact h.distinct C hw he

/-- Every affine observable unchanged by the permitted substitutions
is an affine combination of the frame coordinates. Evaluating on
the axes gives its coefficients without any regularity assumptions. -/
theorem expand (h : M.Frame F o a v) (u : M.Test)
    (hu : ∀ x y, M.Same F x y → u.val x = u.val y) (x : Θ) :
    u.val x - u.val o = ∑ i, v x i * (u.val (a i) - u.val o) := by
  let C := M.cube o a
  let s := ‖v x‖ + 1
  let w := s⁻¹ • v x
  let t := C.r / (C.r + s)
  have hr := C.pos
  have hs : 0 < s := by unfold s; positivity
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨by unfold t; positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hs.le)⟩
  have hw : ‖w‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s⁻¹),
      inv_mul_le_iff₀ hs]
    unfold s
    linarith [norm_nonneg (v x)]
  have e : t = (1-t) * C.r * s⁻¹ := by unfold t; field_simp; ring
  have he : M.Same F (M.mix (C.map 0) x t) (M.mix (C.map w) o t) := by
    rw [h.balance C ht hw, h.origin, sub_zero, ← mul_smul]
    unfold w
    rw [← mul_smul, ← e]
  have hc := hu _ _ he
  rw [u.property _ _ _ ht, u.property _ _ _ ht] at hc
  apply mul_left_cancel₀ (show t ≠ 0 by unfold t; positivity)
  calc
    _ = (1-t) * (u.val (C.map w) - u.val (C.map 0)) := by linarith only [hc]
    _ = _ := by
      rw [C.slope _ w hw, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [w, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc]

/-- Fixing the origin and axes removes the affine ambiguity. -/
theorem unique (h : M.Frame F o a v) {w : Θ → Fin d → ℝ} (e : M.Frame F o a w) :
    v = w := by
  funext x j
  have he := h.expand ⟨_, e.test j⟩ (fun a b hab => congrFun ((e.same a b).mpr hab) j) x
  simpa [e.axes, e.origin] using he.symm

end Frame

end Rati.Learning.Experiments.Mixtures
