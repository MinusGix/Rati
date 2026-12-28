/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real

/-! # From linear crossing bounds to information epochs

A uniform exponential bound for crossing each line implies a
sub-Gaussian maximal inequality before a random clock exceeds t.
The clock need not be monotone or deterministic.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {S T : ℕ → Ω → ℝ} {a b c r t v : ℝ}

def HasLineBound (P : Measure Ω) (S T : ℕ → Ω → ℝ) : Prop :=
  ∀ θ b : ℝ, P.real {ω | ∃ n, b ≤ θ * S n ω - T n ω * θ ^ 2 / 2} ≤ Real.exp (-b)

namespace HasLineBound

private theorem tangent {s u : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (hu : u ≤ t) (hs : 2 * t * v ≤ s ^ 2) :
    let θ := Real.sqrt (2 * t * v) / t
    v ≤ θ * s - u * θ ^ 2 / 2 ∨ v ≤ -θ * s - u * (-θ) ^ 2 / 2 := by
  intro θ
  have hp : 0 ≤ θ := by unfold θ; positivity
  have he : t * θ ^ 2 = 2 * v := by
    unfold θ
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hh : 2 * v ≤ θ * |s| := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (show Real.sqrt (2 * t * v) ≤ |s| from
        (Real.sqrt_le_left (abs_nonneg _)).mpr (by rwa [sq_abs])) hp)
    unfold θ
    rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt (by positivity)]
    field_simp
  have hb := mul_le_mul_of_nonneg_right hu (sq_nonneg θ)
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hh
    exact Or.inl (by linarith only [hh, hb, he])
  rw [abs_of_nonpos h] at hh
  exact Or.inr (by rw [neg_sq]; linarith only [hh, hb, he])

theorem epoch (h : HasLineBound P S T) (ht : 0 < t) (hv : 0 ≤ v) :
    P.real {ω | ∃ n, T n ω ≤ t ∧ 2 * t * v ≤ S n ω ^ 2} ≤ 2 * Real.exp (-v) := by
  let θ := Real.sqrt (2 * t * v) / t
  rw [two_mul (Real.exp _)]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_union_le _ _).trans
    (add_le_add (h θ v) (h (-θ) v)))
  rintro ω ⟨n, hu, hs⟩
  exact (tangent ht hv hu hs).imp (fun h₁ => ⟨n, h₁⟩) fun h₂ => ⟨n, h₂⟩

end HasLineBound
end Rati.Learning
