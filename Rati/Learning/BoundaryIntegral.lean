/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TailSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The upper class integral

Express the series test in continuous information time. An
arbitrary finite initial interval can be discarded.
-/

noncomputable section
namespace Rati.Learning.LogEpoch
open Set Filter
open scoped Topology

variable {j i : ℕ} {a z t : ℝ} {S T : ℕ → ℝ}
variable {B D : ℝ → ℝ} {A F : ℕ → ℝ} {c : ℝ}
open Real
variable {f g : ℝ → ℝ} {x y b : ℝ}
open MeasureTheory

theorem DecreasingTail.integral (h : DecreasingTail f) :
    (Summable fun n : ℕ => f n) ↔ ∃ x : ℝ, IntegrableOn f (Ioi x) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (h.nonneg.and h.decreases)
  have ha {N : ℕ} (hN : b ≤ N) : AntitoneOn f (Ici (N : ℝ)) :=
    fun _ hx y _ hxy => (hb _ (hN.trans hx)).2 y hxy
  have hp {N : ℕ} (hN : b ≤ N) : ∀ t ∈ Ioi (N : ℝ), 0 ≤ f t :=
    fun t ht => (hb t (hN.trans (le_of_lt ht))).1
  constructor
  · intro hs
    obtain ⟨N, hN⟩ := exists_nat_ge b
    exact ⟨N, (ha hN).integrableOn_Ioi_of_summable_comp_add
      ((summable_nat_add_iff N).mpr hs) (hp hN)⟩
  rintro ⟨x, hx⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max b x)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hN
  exact (ha h₁).summable_of_integrableOn_Ioi (hx.mono_set (Ioi_subset_Ioi h₂)) (hp h₁)

def integrand (B : ℝ → ℝ) (t : ℝ) := √(B t) * exp (-(B t / 2)) / t

theorem change_clock (B : ℝ → ℝ) (x : ℝ) :
    IntegrableOn (integrand B) (Ioi (exp x)) ↔ IntegrableOn (density B) (Ioi x) := by
  rw [← Real.image_exp_Ioi,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi (f' := exp) (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
      (Real.exp_monotone.monotoneOn _)]
  unfold density
  simp only [smul_eq_mul, integrand, mul_div_cancel₀ _ (exp_pos _).ne']

/-- The integral criterion for a squared standardized boundary. -/
theorem Boundary.integral (h : Boundary B) :
    UpperClass B ↔ ∃ x : ℝ, IntegrableOn (integrand B) (Ioi x) := by
  rw [h.series, h.decreasing.integral]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨exp x, (change_clock B x).mpr hx⟩
  rintro ⟨x, hx⟩
  exact ⟨x, (change_clock B x).mp (hx.mono_set (Ioi_subset_Ioi
    ((lt_add_one x).le.trans (Real.add_one_le_exp x))))⟩

end Rati.Learning.LogEpoch
