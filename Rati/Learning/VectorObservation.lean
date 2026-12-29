/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MixtureCube
import Rati.Math.FiniteKernel

/-!
# A changing list of affine observations cannot hide a needed dimension

On each cube a short list leaves an invisible unit shift. Pass
to a limit of shifts and apply the moving alternatives argument in
every background. The two limiting points are interchangeable even
if today's invisible shift is visible tomorrow.
-/

noncomputable section
namespace Rati.Learning.Experiments.Mixtures
open Filter Set
open scoped Topology

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {M : Mixtures Θ} {F : Θ → D} {A I : ℕ → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (I i)] {P : Sequence Θ A} {R : Rule A D}
    {u : ∀ i, I i → M.Test} {J : Type*} [Fintype J] {o : Θ} {a : J → Θ}

/-- The observation law can use the list of affine test results in
any way. Only the final observation probabilities need be continuous. -/
structure Observes (P : Sequence Θ A) (u : ∀ i, I i → M.Test) : Prop where
  same : ∀ i x y, (∀ j, (u i j).val x = (u i j).val y) → P i x = P i y
  continuous : ∀ i w, Continuous fun x => P i x w

omit [∀ i, Fintype (I i)] in
theorem Observes.respects (h : Observes P u) (hc : Consistent P F R) : M.Respects F := by
  intro x y he
  by_contra hn
  obtain ⟨i, hi⟩ := ((hc.separates (dist_pos.mpr hn)).eventually_lt_const zero_lt_one).exists
  rw [h.same i x y (fun j => congrFun he (u i j)), tvDist_self, sub_zero] at hi
  exact lt_irrefl _ hi

omit [∀ i, Fintype (I i)] in
theorem Observes.subsequence (h : Observes P u) (φ : ℕ → ℕ) :
    Observes (M := M) (A := fun i => A (φ i)) (I := fun i => I (φ i))
      (fun i => P (φ i)) (fun i => u (φ i)) := ⟨fun i => h.same (φ i), fun i => h.continuous (φ i)⟩

open Metric

theorem Cube.hidden (C : M.Cube o a) {K : Type*} [Fintype K]
    (f : K → M.Test) (h : Fintype.card K < Fintype.card J) :
    ∃ v : J → ℝ, ‖v‖ = 1 ∧ ∀ x ∈ ball (0 : J → ℝ) 1, ∀ k,
      (f k).val (C.map x) = (f k).val (C.map (x + v)) := by
  let B (j : J) (k : K) := (f k).val (a j) - (f k).val o
  obtain ⟨v, hv, he⟩ := Math.finite_kernel B h
  refine ⟨v, hv, fun x hx k => Eq.symm (sub_eq_zero.mp ?_)⟩
  rw [C.shift _ (by simpa [mem_ball] using hx) hv]
  exact (congrArg (C.r * ·) (he k)).trans (mul_zero _)

omit [∀ i, Fintype (I i)] in
theorem Cube.moving (C : M.Cube o a) (h : Observes P u) (hc : Consistent P F R)
    (hf : Continuous F) {v : J → ℝ} {w : ℕ → J → ℝ} (hw : Tendsto w atTop (𝓝 v))
    (he : ∀ i, ∀ x ∈ ball (0 : J → ℝ) 1, ∀ k,
      (u i k).val (C.map x) = (u i k).val (C.map (x + w i))) :
    M.Same F (C.map 0) (C.map v) := by
  classical
  intro z t ht
  let U := ball (0 : J → ℝ) 1
  have : BaireSpace U := isOpen_ball.baireSpace
  let f (x : J → ℝ) := M.mix z (C.map x) t
  have cf : Continuous f :=
    M.continuous.comp (continuous_const.prodMk (C.continuous.prodMk continuous_const))
  let g (x : U) := f (x.val + v)
  have cg : Continuous g := cf.comp (continuous_subtype_val.add continuous_const)
  have e : ∀ x : U, F (f x.val) = F (g x) := by
    refine hc.moving (hf.comp (cf.comp continuous_subtype_val)) (hf.comp cg)
      (fun i w => (h.continuous i w).comp cg) ?_
    intro x
    let b (i) := x.val + w i - v
    have hb : Tendsto b atTop (𝓝 x.val) := by
      simpa [b] using (hw.const_add x.val).sub_const v
    have hu : ∀ᶠ i in atTop, b i ∈ U := hb.eventually (isOpen_ball.mem_nhds x.property)
    let y (i) : U := if hi : b i ∈ U then ⟨b i, hi⟩ else x
    have hy : ∀ᶠ i in atTop, (y i).val = b i := hu.mono fun i hi => by simp [y, hi]
    refine ⟨y, tendsto_subtype_rng.mpr (hb.congr' (hy.mono fun _ hi => hi.symm)),
      Eventually.frequently ?_⟩
    filter_upwards [hy] with i hi
    apply h.same
    intro k
    unfold g f
    rw [hi, show b i + v = x.val + w i from sub_add_cancel _ _,
      (u i k).property _ _ _ ht, (u i k).property _ _ _ ht, he i x.val x.property k]
  simpa [g, f] using e ⟨0, mem_ball_self one_pos⟩

/-- An insufficient number of tests infinitely often forces a pair
of interchangeable parameters on the cube. -/
theorem Cube.obstruction (C : M.Cube o a) (h : Observes P u) (hc : Consistent P F R)
    (hf : Continuous F) (small : ∃ᶠ i in atTop, Fintype.card (I i) < Fintype.card J) :
    ∃ v : J → ℝ, ‖v‖ = 1 ∧ M.Same F (C.map 0) (C.map v) := by
  have he (n : ℕ) : ∃ i, n ≤ i ∧ Fintype.card (I i) < Fintype.card J := by
    obtain ⟨i, hi, hn⟩ := (small.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨i, hn, hi⟩
  choose φ hφ hs using he
  choose w hw hu using fun i => C.hidden (u (φ i)) (hs i)
  have hmem (i) : w i ∈ sphere (0 : J → ℝ) 1 := by simp [hw]
  obtain ⟨v, hv, ψ, hψ, ht⟩ := (isCompact_sphere _ _).tendsto_subseq hmem
  have hd := (tendsto_atTop_mono hφ tendsto_id).comp hψ.tendsto_atTop
  exact ⟨v, by simpa [mem_sphere] using hv,
    C.moving (h.subsequence (φ ∘ ψ)) (hc.subsequence hd) hf ht fun i => hu (ψ i)⟩

theorem Cube.distinct [Nonempty Θ] (C : M.Cube o a) (hr : M.Respects F) (hf : Continuous F)
    (hi : LinearIndependent ℝ (fun j => value hr hf (a j) - value hr hf o))
    {v : J → ℝ} (hv : ‖v‖ = 1) : ¬ M.Same F (C.map 0) (C.map v) := by
  intro he
  have ht := (same_iff hr hf).mp he.symm
  rw [value, value, ← sub_eq_zero, ← map_sub, C.read (by linarith), map_smul, map_sum] at ht
  simp only [map_smul, map_sub, smul_eq_zero, C.pos.ne', false_or] at ht
  have hz : v = 0 := funext fun i => Fintype.linearIndependent_iff.mp hi v ht i
  rw [hz, norm_zero] at hv
  exact zero_ne_one hv

/-- Independent changes in the decision after arbitrary mixtures
require at least as many affine observations, eventually. -/
theorem Observes.dimension [Nonempty Θ] (h : Observes P u) (hc : Consistent P F R)
    (hf : Continuous F) (hr : M.Respects F)
    (hi : LinearIndependent ℝ (fun j => value hr hf (a j) - value hr hf o)) :
    ∀ᶠ i in atTop, Fintype.card J ≤ Fintype.card (I i) := by
  by_contra! hs
  let C := M.cube o a
  obtain ⟨v, hv, he⟩ := C.obstruction h hc hf hs
  exact C.distinct hr hf hi hv he

end Rati.Learning.Experiments.Mixtures
