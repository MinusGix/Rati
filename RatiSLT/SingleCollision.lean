/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SingleModulus
import RatiSLT.PooledDiffuse

/-! # One mismatch cannot identify a mean

A point at one half and an explicit mixture on zero and one
give exactly the same response law at this mismatch. Their
mean difference is strictly positive.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}

theorem positive_tanh (hd : 0 < d) : 0 < tanh d := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hd) (cosh_pos _)

theorem half_response (d : ℝ) :
    ((1 + tanh (d / 2) ^ 2) / 2) * tanh d = tanh (d / 2) := by
  suffices h : ∀ t : ℝ, ((1 + tanh t ^ 2) / 2) * tanh (t + t) = tanh t by
    simpa only [add_halves] using h (d/2)
  intro t
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh (t+t), sinh_add, cosh_add]
  have h₁ := cosh_pos t
  have h₂ : 0 < cosh t * cosh t + sinh t * sinh t := by
    rw [← cosh_add]
    exact cosh_pos _
  field_simp
  ring

def responseGap (d : ℝ) := tanh (d / 2) ^ 2 / 2

theorem responseGap_pos (hd : 0 < d) : 0 < responseGap d :=
  half_pos (pow_pos (positive_tanh (half_pos hd)) 2)

def midpointSignal : Signal := ⟨1/2, by constructor <;> norm_num⟩

theorem response_collision (hd : 0 < d) :
    ∃ μ ν : Population, (records 1 d).population μ = (records 1 d).population ν ∧
      moment 1 μ - moment 1 ν = responseGap d := by
  let t : unitInterval := ⟨(1 + tanh (d / 2) ^ 2) / 2, by
    have h := positive_tanh (half_pos hd)
    exact ⟨by positivity, by nlinarith only [h, tanh_lt_one (d/2)]⟩⟩
  refine ⟨path (point zeroSignal) (point high) t, point midpointSignal, ?_, ?_⟩
  · refine record_eq_of_linked ?_
    have hl : linkedMoment d 1 (path (point zeroSignal) (point high) t) =
        (1 - t.val) * linkedMoment d 1 (point zeroSignal) +
          t.val * linkedMoment d 1 (point high) :=
      populationMean_mix _ _ _ _ _ (linked_integrable d 1 _) (linked_integrable d 1 _)
    rw [hl, point_linked, point_linked, point_linked]
    simpa [t, zeroSignal, high, midpointSignal, div_eq_mul_inv] using half_response d
  rw [path_moment, point_moment, point_moment, point_moment]
  simp only [zeroSignal, high, midpointSignal, t, responseGap, pow_one]
  ring

end Rati.SLT.DiscountProbe.FreshPanel
