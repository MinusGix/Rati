/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ForecastContinuity

/-!
# Passing an optimal storage problem to the posterior limit

It suffices to know the limiting loss of each fixed menu. The best
loss at each changing horizon converges to an attained optimum. Its
vanishing is exactly the condition for preserving all decision values.
-/

noncomputable section
namespace Rati.Learning.Channel.Forecast
open Set Rati.Math DecisionTest Filter
open scoped Topology

variable {Θ M : Type} [Fintype Θ] [Fintype M] [Nonempty M]
  {Z : ℕ → Type} [∀ n, Fintype (Z n)] {π : ProbDist Θ ℝ}
  {F : ∀ n, Channel Θ (Z n) ℝ} {v : (M → ProbDist Θ ℝ) → ℝ}

private theorem cluster
    (h : ∀ C, Tendsto (fun n => distortion π (F n) C) atTop (𝓝 (v C)))
    (φ : ℕ → ℕ) (a : Tendsto φ atTop atTop) :
    ∃ (C : M → ProbDist Θ ℝ) (ψ : ℕ → ℕ), (∀ D, v C ≤ v D) ∧
      Tendsto (fun n => budget π (F (φ (ψ n))) M) atTop (𝓝 (v C)) := by
  choose U e using fun n => (minimum π (F (φ n)) M).1
  obtain ⟨C, ψ, b, l⟩ := subsequence U
  have t := a.comp b.tendsto_atTop
  have u := moving C π (fun n => F (φ (ψ n))) (U ∘ ψ) l
  have w : Tendsto (fun n => budget π (F (φ (ψ n))) M) atTop (𝓝 (v C)) := by
    simpa only [Function.comp_apply, e, sub_add_cancel, zero_add] using u.add ((h C).comp t)
  exact ⟨C, ψ, fun D => le_of_tendsto_of_tendsto' w ((h D).comp t)
    (fun _ => least _ _ D), w⟩

theorem optimum_limit
    (h : ∀ C, Tendsto (fun n => distortion π (F n) C) atTop (𝓝 (v C))) :
    ∃ C, (∀ D, v C ≤ v D) ∧ Tendsto (fun n => budget π (F n) M) atTop (𝓝 (v C)) := by
  obtain ⟨C, _, e, _⟩ := cluster h (fun n => n) tendsto_id
  refine ⟨C, e, tendsto_of_subseq_tendsto fun φ a => ?_⟩
  obtain ⟨D, ψ, b, l⟩ := cluster h φ a
  rw [le_antisymm (e D) (b C)]
  exact ⟨ψ, l⟩

variable [Nonempty Θ] [∀ n, Nonempty (Z n)]

/-- All later bounded tasks under all priors, jointly in the limit. -/
def RetainsValues {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (F : ∀ n, Channel Θ (Z n) ℝ) (G : ∀ n, Channel (Z n) (D n) ℝ) :=
  Tendsto (fun n => ((G n).comp (F n)).deficiency (F n)) atTop (𝓝 0)

variable {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]

theorem sufficient_limit [∀ n, DecidableEq (D n)] (p : ∀ i, 0 < π i)
    (k : Tendsto (fun n => budget π (F n) (D n)) atTop (𝓝 0)) :
    ∃ d : ∀ n, Z n → D n, RetainsValues F (fun n => ofDet (d n)) := by
  let c := finMin π.prob
  have b : 0 < c := min_prior_pos p
  choose d e using fun n => sufficient (M := D n) π (F n) b (finMin_le π.prob)
  have w := (k.div_const (2 * c^2)).sqrt
  rw [zero_div, Real.sqrt_zero] at w
  refine ⟨d, squeeze_zero (fun _ => deficiency_nonneg) (fun n => ?_) w⟩
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity : 0 < 2 * c^2)).mpr (e n))

theorem storage_iff (p : ∀ i, 0 < π i) :
    (∃ G : ∀ n, Channel (Z n) (D n) ℝ, RetainsValues F G) ↔
      Tendsto (fun n => budget π (F n) (D n)) atTop (𝓝 0) := by
  classical
  refine ⟨fun ⟨G, a⟩ => squeeze_zero (fun n => budget_nonneg π (F n) (D n))
    (fun n => obstruction π (F n) (G n)) a, fun b => ?_⟩
  obtain ⟨d, e⟩ := sufficient_limit p b
  exact ⟨_, e⟩

/-- A fixed menu suffices whenever any alphabet of that size can
preserve all values, even with changing randomized encoding rules. -/
theorem fixed_iff (p : ∀ i, 0 < π i)
    (h : ∀ C, Tendsto (fun n => distortion π (F n) C) atTop (𝓝 (v C))) :
    (∃ G : ∀ n, Channel (Z n) M ℝ, RetainsValues F G) ↔ ∃ C, v C = 0 := by
  rw [storage_iff p]
  obtain ⟨C, _, u⟩ := optimum_limit h
  refine ⟨fun l => ⟨C, tendsto_nhds_unique u l⟩, fun ⟨D, e⟩ => ?_⟩
  exact squeeze_zero (fun n => budget_nonneg _ _ _)
    (fun n => least _ _ D) (e ▸ h D)

end Rati.Learning.Channel.Forecast
