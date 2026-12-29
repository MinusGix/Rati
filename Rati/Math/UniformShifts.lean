/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.Tactic.Linarith

/-!
# Pointwise convergence cannot hide a moving translation

On a ball, remove a set small enough that every unit shift still
has two good endpoints. Egorov gives one such exceptional set for
all sufficiently late terms, even for merely pointwise convergence.
-/

public section
namespace Rati.Math

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V]

theorem small_pair_shift {f : ℕ → V → ℝ}
    (m : ∀ i, Measurable (f i)) (h : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ v : V, ‖v‖ = 1 → ∃ x ∈ ball (0 : V) 1,
      f i x < 1 / 2 ∧ f i (x + v) < 1 / 2 := by
  let μ : Measure V := Measure.addHaar
  let B := ball (0 : V) 1
  have hp : 0 < μ B := measure_ball_pos μ 0 zero_lt_one
  have hf : μ B ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨t, _, _, ht, u⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := μ)
    (g := fun _ => (0 : ℝ)) (s := ball (0 : V) 2)
    (fun i => (m i).stronglyMeasurable) stronglyMeasurable_const measurableSet_ball
    measure_ball_lt_top.ne (ae_of_all _ fun x _ => h x)
    (ENNReal.half_pos (ENNReal.half_pos hp.ne').ne')
  have a : μ t + μ t < μ B := by
    apply lt_of_le_of_lt (add_le_add ht ht)
    rw [ENNReal.add_halves]
    exact ENNReal.half_lt_self hp.ne' hf
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp u) (1 / 2) (by norm_num)] with i hi v hv
  have p : ¬ B ⊆ t ∪ (fun x => x + v) ⁻¹' t := by
    intro e
    have g := (measure_mono (μ := μ) e).trans (measure_union_le _ _)
    rw [measure_preimage_add_right] at g
    exact a.not_ge g
  obtain ⟨x, hx, hxt⟩ := Set.not_subset.mp p
  have h₁ : ‖x‖ < 1 := by simpa [B, mem_ball] using hx
  have h₂ : ‖x + v‖ < 2 := (norm_add_le x v).trans_lt (by linarith)
  have g (y : V) (b : ‖y‖ < 2) (e : y ∉ t) : f i y < 1 / 2 := by
    have w := hi y ⟨by simpa [mem_ball] using b, e⟩
    exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using w)
  exact ⟨x, hx, g x (by linarith) (fun e => hxt (Or.inl e)),
    g (x + v) h₂ (fun e => hxt (Or.inr e))⟩

omit [MeasurableSpace V] [BorelSpace V] in
/-- Uniform separation over all possible directions follows from
compactness and injectivity on the larger ball. -/
theorem separate_shifts {D : Type*} [MetricSpace D] {F : V → D} (h : Continuous F)
    (e : InjOn F (closedBall 0 2)) :
    ∃ ε > (0 : ℝ), ∀ v : V, ‖v‖ = 1 → ∀ x ∈ ball (0 : V) 1,
      2 * ε ≤ dist (F x) (F (x + v)) := by
  let K := closedBall (0 : V) 1 ×ˢ sphere (0 : V) 1
  by_cases b : K.Nonempty
  · have k : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    obtain ⟨⟨x, v⟩, ⟨hx, hv⟩, g⟩ := k.exists_isMinOn b
      ((h.comp continuous_fst).dist (h.comp (continuous_fst.add continuous_snd))).continuousOn
    have l : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx
    have p : ‖v‖ = 1 := by simpa [mem_sphere] using hv
    have a : 0 < dist (F x) (F (x + v)) := by
      apply dist_pos.mpr
      intro r
      have a₁ : x ∈ closedBall (0 : V) 2 := by
        simpa [mem_closedBall] using l.trans (by norm_num : (1 : ℝ) ≤ 2)
      have a₂ : x + v ∈ closedBall (0 : V) 2 := by
        simpa [mem_closedBall] using (norm_add_le x v).trans (show ‖x‖ + ‖v‖ ≤ 2 by linarith)
      have z := e a₁ a₂ r
      have t : v = 0 := add_left_cancel (z.symm.trans (add_zero x).symm)
      simp [t] at p
    refine ⟨_, half_pos a, fun w hw y hy => ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact g (show (y, w) ∈ K from ⟨ball_subset_closedBall hy, by simpa [mem_sphere] using hw⟩)
  exact ⟨1, zero_lt_one, fun v hv x hx => (b ⟨(x, v), ball_subset_closedBall hx,
    by simpa [mem_sphere] using hv⟩).elim⟩

end Rati.Math
