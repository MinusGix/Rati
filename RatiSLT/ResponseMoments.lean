/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchMatching

/-! # Observable moments after rescaling by the known mismatch -/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}

def scaledMoment (d : ℝ) (k : ℕ) (μ : Population) :=
  populationMean (fun x => response d x ^ k) μ

theorem scaled_integrable (d : ℝ) (k : ℕ) (μ : Population) :
    Integrable (fun x => response d x ^ k) (μ : Measure Signal) := by
  simp only [response, div_pow]
  exact (linked_integrable d k μ).div_const _

theorem scaled_zero (d : ℝ) (μ : Population) : scaledMoment d 0 μ = 1 := by
  simp [scaledMoment, populationMean]

theorem linked_scaled (hd : d ≠ 0) (k : ℕ) (μ : Population) :
    linkedMoment d k μ = scaledMoment d k μ * d ^ k := by
  rw [scaledMoment, populationMean, ← integral_mul_const]
  simp only [response, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  rfl

theorem scaled_bias (hd : 0 < d) (k : ℕ) (μ : Population) :
    |scaledMoment d k μ - moment k μ| ≤ k * d ^ 2 := by
  rw [scaledMoment, moment, populationMean, populationMean, ← integral_sub
    (scaled_integrable _ _ _) (power_integrable _ _), ← Real.norm_eq_abs]
  have hb : ∀ᵐ x ∂(μ : Measure Signal), ‖response d x ^ k - power k x‖ ≤ k * d ^ 2 :=
    .of_forall fun x => (Real.norm_eq_abs _).trans_le (power_bias hd x k)
  simpa using norm_integral_le_of_norm_le_const hb

theorem Vanishing.scaled_limit (hs : Vanishing S) (k : ℕ) (μ : Population) :
    Tendsto (fun i => scaledMoment (S.d i) k μ) atTop (𝓝 (moment k μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hs.positive.mono fun _ hi => (Real.norm_eq_abs _).trans_le (scaled_bias hi k μ))
  simpa using (hs.limit.pow 2).const_mul (k : ℝ)

theorem Vanishing.response_limit (hs : Vanishing S) (x : Signal) :
    Tendsto (fun i => response (S.d i) x) atTop (𝓝 x.val) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hs.positive.mono fun _ hi => (Real.norm_eq_abs _).trans_le (response_bias hi x))
  simpa using hs.limit.pow 2

/-- Equality of the first m rescaled moments suffices for exact
equality of the distributions on m actions, at every nonzero d. -/
theorem records_eq (hd : d ≠ 0) (h : ∀ j ≤ m, scaledMoment d j μ = scaledMoment d j ν) :
    (records m d).population μ = (records m d).population ν := by
  have he := reference_expansion m d μ ν
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [linked_scaled hd, linked_scaled hd, h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
      sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])] at he
  rw [ProbDist.referenceDistance, Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => div_nonneg (sq_nonneg _) (fair_pos m a).le)] at he
  ext a
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
    (he a (Finset.mem_univ a))).resolve_right (fair_pos m a).ne'))

end Rati.SLT.DiscountProbe.FreshPanel
