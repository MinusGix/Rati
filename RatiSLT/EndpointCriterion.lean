/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CostlyPrior
import RatiSLT.EndpointRisk
import Rati.Learning.EndpointScore
import Rati.Learning.SampleSimulation

/-! # Learning under every fixed prior with changing stakes

For compact convex panel models, bound the price times the costly
loss inside a unit ball of the endpoint in triangular discrimination
of the expected counts. Boundedness suffices, including at critical
growth, and the converse gives one prior with positive residual risk.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [TopologicalSpace W]
namespace PricedChoice
open Panels

variable (D : PricedChoice W) {C : ℕ → ℝ}

/-- Only a one-sided neighborhood matters when the price diverges. -/
def BoundedAtEndpoint (J : ℕ → W → ℝ) (C : ℕ → ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ n in atTop, ∀ w, J n w ≤ 1 → C n * D.costly w ≤ K

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    {Y : ∀ n, I n → Type*} [∀ n i, Fintype (Y n i)]
    {p : ∀ n i, W → ProbDist (Y n i) ℝ} {N : ∀ n, I n → ℕ}
    {M : Mixtures W} [MeasurableSpace W]
    {P : ∀ n, LawFamily W (Data (N n) (Y n))}

theorem unbounded_nearby (he : ∀ n, (P n).law = joint (N n) (p n))
    (ha : ∀ n, AffineLaws M (p n)) (hm : M.Affine D.costly)
    (h : ¬ D.BoundedAtEndpoint (fun n => separation (N n) (p n) D.endpoint) C) :
    D.UnboundedNearby P C := by
  intro r hr δ hδ j
  let t := min 1 (δ ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have hh : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, min_le_left _ _⟩
  obtain ⟨n, hn, w, hw, hu⟩ : ∃ n ≥ j, ∃ w, separation (N n) (p n) D.endpoint w ≤ 1 ∧
      r / t < C n * D.costly w := by
    by_contra! hx
    exact h ⟨r / t, by positivity, eventually_atTop.mpr ⟨j, hx⟩⟩
  refine ⟨n, hn, M.mix D.endpoint w t, ?_, ?_⟩
  · rw [hm _ _ _ hh, D.zero, mul_zero, zero_add, mul_left_comm (C n), mul_comm t]
    exact ((div_lt_iff₀ ht).mp hu).le
  rw [he n]
  have hv := (ha n).segment (N n) D.endpoint w (left_mem_Icc.mpr zero_le_one) hh ht.le
  rw [M.left, sub_zero] at hv
  have hd := (ProbDist.tv_sq_triangular _ _).trans
    ((joint_discrimination _ _ _ _).trans (hv.trans
      ((mul_le_of_le_one_right ht.le hw).trans (min_le_right 1 (δ ^ 2)))))
  exact le_of_sq_le_sq ((le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans hd) hδ.le

variable [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]

theorem all_priors_iff (he : ∀ n, (P n).law = joint (N n) (p n))
    (hp : ∀ n, ContinuousLaws (p n)) (ha : ∀ n, AffineLaws M (p n))
    (hm : M.Affine D.costly) (hc : Tendsto C atTop atTop) :
    (∀ ρ : ProbabilityMeasure W,
      Tendsto (fun n => (P n).optimalRisk (ρ : Measure W) (D.regret (C n))) atTop (𝓝 0)) ↔
      D.BoundedAtEndpoint (fun n => separation (N n) (p n) D.endpoint) C := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨ρ, _, u, hu, ht⟩ := D.counterprior hc (D.unbounded_nearby he ha hm hn)
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
    exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) D.safe_pos).ne
      (tendsto_nhds_unique ((h ρ).comp hu) ht)
  rintro ⟨K, hK, hk⟩ ρ
  apply D.learns_of_tilt _ hc hK
  filter_upwards [hk] with n hn
  rw [he n]
  refine endpoint_tilt (g := fun w => C n * D.costly w / K) (hp n) (ha n)
    ((continuous_const.mul D.costly_continuous).div_const _) ?_ (by simp) ?_
  · intro x y t ht
    dsimp only
    rw [hm _ _ _ ht]
    ring
  exact fun w hw => (div_le_one hK).mpr (hn w hw)

end PricedChoice

end Rati.SLT.LawFamily
