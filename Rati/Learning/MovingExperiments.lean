/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Experiments
import Rati.Math.MovingCoincidence

/-! # Pointwise consistency and moving alternatives

Let experiments at every parameter in one family agree infinitely
often with experiments at nearby parameters of another family. A
consistent learner cannot distinguish their continuous targets.
The claim holds with only pointwise convergence in probability.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ D : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)]
variable [MetricSpace D] {P : Sequence Θ A} {F : Θ → D} {R : Rule A D}

theorem Consistent.expect_limit (hc : Consistent P F R) (x : Θ)
    {u : D → ℝ} (hu : Continuous u) (hb : ∀ z, u z ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => (P i x).expect (fun a => u (R i a))) atTop (𝓝 (u (F x))) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := F x))
    (ε / 2) (half_pos hε)
  filter_upwards [(hc x δ hδ).eventually (gt_mem_nhds (half_pos hε))] with i hi
  let b (a : A i) := if δ ≤ dist (R i a) (F x) then (1 : ℝ) else 0
  have h (a : A i) : |u (R i a) - u (F x)| ≤ ε / 2 + b a := by
    unfold b
    split
    · rw [abs_le]
      constructor <;> linarith [(hb (R i a)).1, (hb (R i a)).2, (hb (F x)).1, (hb (F x)).2]
    · rename_i h
      rw [add_zero, ← Real.dist_eq]
      exact (hd (lt_of_not_ge h)).le
  have hh := (P i x).expect_mono (fun a => (abs_le.mp (h a)).2)
  have hl := (P i x).expect_mono (fun a => (abs_le.mp (by
    rw [abs_sub_comm]
    exact h a : |u (F x) - u (R i a)| ≤ ε / 2 + b a)).2)
  rw [ProbDist.expect_sub, ProbDist.expect_const, ProbDist.expect_add,
    ProbDist.expect_const] at hh hl
  change (P i x).expect b < ε / 2 at hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The parameter at which the second experiment is evaluated can
move with i. Fixed-pair total variation bounds need not detect this
obstruction. -/
theorem Consistent.moving {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (hc : Consistent P F R) {f g : X → Θ}
    (hf : Continuous (F ∘ f)) (hg : Continuous (F ∘ g))
    (hp : ∀ i a, Continuous fun x => P i (g x) a)
    (h : ∀ x, ∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧
      ∃ᶠ i in atTop, P i (f x) = P i (g (y i))) :
    ∀ x, F (f x) = F (g x) := by
  intro x
  let u := fun z => min 1 (dist z (F (g x)))
  have hu : Continuous u := continuous_const.min (continuous_id.dist continuous_const)
  have hb (z : D) : u z ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one dist_nonneg, min_le_left _ _⟩
  have he := Math.moving_coincidence (hu.comp hf) (hu.comp hg)
    (u := fun i z => (P i (f z)).expect fun a => u (R i a))
    (v := fun i z => (P i (g z)).expect fun a => u (R i a))
    (fun i => continuous_finsetSum _ fun a _ => (hp i a).mul continuous_const)
    (fun z => hc.expect_limit _ hu hb) (fun z => hc.expect_limit _ hu hb) (by
      intro z
      obtain ⟨y, hy, hz⟩ := h z
      exact ⟨y, hy, hz.mono fun i hi => by rw [hi]⟩)
  by_contra hn
  have h' : u (F (f x)) = u (F (g x)) := congrFun he x
  have hh : 0 < u (F (f x)) := lt_min one_pos (dist_pos.mpr hn)
  rw [h'] at hh
  simp [u] at hh

end Rati.Learning.Experiments
