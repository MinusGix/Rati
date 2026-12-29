/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ForecastGrowing
import RatiSLT.StableRecord

/-!
# What if even the posterior probabilities have to be kept?

For finite hypotheses and binary action streams, exactly preserving
all expected decision values in the limit requires one label for
each essentially distinct limiting posterior. When no such finite
list exists, every fixed alphabet leaves a positive value gap.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel JointOverlap
open scoped Topology

open Forecast

variable {Θ M : Type} [Fintype Θ] [Fintype M] [Nonempty M]
  {π : ProbDist Θ ℝ} {F : Θ → ProbePlan} {x : Θ → ℝ}

/-- Ignore null sets under each of the state laws. -/
def represents (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (C : M → ProbDist Θ ℝ) :=
  ∀ i (hi : 0 < π i), ∀ᵐ s ∂(F i).actionLaw (x i),
    ∃ m, limitPosterior π F x i hi s = C m

theorem distortion_limit (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (C : M → ProbDist Θ ℝ) :
    Tendsto (fun n => distortion π (recordChannel F x n) C) atTop
      (𝓝 (limitingMean π F x (nearest C))) :=
  predictive_mean_limit π F x (continuous_nearest C) (nearest_bound C)

theorem represents_iff (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (C : M → ProbDist Θ ℝ) :
    represents π F x C ↔ limitingMean π F x (nearest C) = 0 := by
  rw [limitingMean_zero_iff π F x (continuous_nearest C)
    (fun _ => nearest_nonneg _ _) (nearest_bound C)]
  simp only [represents, nearest_zero]

theorem value_size (F : Θ → ProbePlan) (x : Θ → ℝ) (p : ∀ i, 0 < π i) :
    (∃ G : ∀ n, Channel (Row n) M ℝ, RetainsValues (recordChannel F x) G) ↔
      ∃ C : M → ProbDist Θ ℝ, represents π F x C := by
  have _ : Nonempty Θ := ⟨π.exists_pos.choose⟩
  simp only [represents_iff]
  exact fixed_iff p (distortion_limit π F x)

theorem forecast_gap (F : Θ → ProbePlan) (x : Θ → ℝ) (π : ProbDist Θ ℝ)
    (h : ¬ ∃ C : M → ProbDist Θ ℝ, represents π F x C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ Forecast.budget π (recordChannel F x n) M := by
  obtain ⟨C, _, l⟩ := optimum_limit (distortion_limit (M := M) π F x)
  have b : 0 ≤ limitingMean π F x (nearest C) :=
    ge_of_tendsto l (Eventually.of_forall fun _ => budget_nonneg _ _ _)
  have a := b.lt_of_ne fun e => h ⟨C, (represents_iff _ _ _ _).mpr e.symm⟩
  refine ⟨_, half_pos a, ?_⟩
  exact (l.eventually (lt_mem_nhds (half_lt_self a))).mono fun _ h => h.le

variable [Nonempty Θ]

/-- The gap is uniform in the horizon after a single cutoff and in
the encoder, which may use independent randomness. -/
theorem value_gap (F : Θ → ProbePlan) (x : Θ → ℝ) (π : ProbDist Θ ℝ)
    (h : ¬ ∃ C : M → ProbDist Θ ℝ, represents π F x C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ G : Channel (Row n) M ℝ,
      ε ≤ (G.comp (recordChannel F x n)).deficiency (recordChannel F x n) := by
  obtain ⟨ε, e, l⟩ := forecast_gap _ _ _ h
  refine ⟨ε, e, ?_⟩
  filter_upwards [l] with n hn G
  exact hn.trans (obstruction π _ G)

/-- For an infinite collection of essential posteriors any speed of
growth suffices, but the alphabet must eventually exceed every fixed size. -/
theorem value_growth {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (F : Θ → ProbePlan) (x : Θ → ℝ) (π : ProbDist Θ ℝ)
    (h : ∀ m : ℕ, ¬ ∃ C : Fin (m + 1) → ProbDist Θ ℝ, represents π F x C) :
    (∃ G : ∀ n, Channel (Row n) (D n) ℝ, RetainsValues (recordChannel F x) G) ↔
      Tendsto (fun n => Fintype.card (D n)) atTop atTop := by
  classical
  refine ⟨fun ⟨G, a⟩ => necessary π _ a (fun m => forecast_gap _ _ _ (h m)), fun a => ?_⟩
  obtain ⟨_, k⟩ := Forecast.enough (recordChannel F x) a
  exact ⟨_, k⟩

end Rati.SLT.DiscountProbe.ProbePlan
