/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.Basic

/-! # Adjusting finitely many power sums at moving nodes -/

public section
namespace Rati.Math
open Filter Matrix Set
open scoped Topology Matrix

/-- For nodes approaching distinct limits, vanishing errors in the
first k power sums can be canceled exactly by vanishing corrections
to the weights. The order-zero equation controls total mass. -/
theorem moment_correction {k : ℕ} {a : Fin k → ℝ} {v b : ℕ → Fin k → ℝ}
    (ha : Function.Injective a) (hv : ∀ j, Tendsto (fun i => v i j) atTop (𝓝 (a j)))
    (hb : ∀ j, Tendsto (fun i => b i j) atTop (𝓝 0)) :
    ∃ c : ℕ → Fin k → ℝ, (∀ j, Tendsto (fun i => c i j) atTop (𝓝 0)) ∧
      ∀ᶠ i in atTop, ∀ l : Fin k, ∑ j, v i j ^ l.val * c i j = b i l := by
  let M := fun w : Fin k → ℝ => (vandermonde w)ᵀ
  have hM : Continuous M := continuous_matrix fun i j => by
    simp only [M, transpose_apply, vandermonde_apply]
    exact (continuous_apply j).pow _
  have hdet : (M a).det ≠ 0 := by
    rw [show M a = (vandermonde a)ᵀ from rfl, det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr ha
  have hi : ContinuousAt Ring.inverse (M a).det := by
    simp only [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  have hv' : Tendsto v atTop (𝓝 a) := tendsto_pi_nhds.mpr hv
  have hb' : Tendsto b atTop (𝓝 0) := tendsto_pi_nhds.mpr hb
  have ht := (continuousAt_matrix_inv (M a) hi).tendsto.comp ((hM.tendsto a).comp hv')
  refine ⟨fun i => (M (v i))⁻¹ *ᵥ b i, ?_, ?_⟩
  · have hm : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have hl := (hm.tendsto ((M a)⁻¹, 0)).comp (ht.prodMk_nhds hb')
    simp only [mulVec_zero] at hl
    exact tendsto_pi_nhds.mp hl
  have hh := (hM.matrix_det.tendsto a).comp hv'
  filter_upwards [hh.eventually (isOpen_ne.mem_nhds hdet)] with i hne l
  have he : M (v i) *ᵥ ((M (v i))⁻¹ *ᵥ b i) = b i := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne), one_mulVec]
  simpa only [mulVec, dotProduct, M, transpose_apply, vandermonde_apply] using congrFun he l

end Rati.Math
