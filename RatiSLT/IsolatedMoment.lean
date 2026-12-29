/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SignedWeights
import Rati.Math.VandermondeEstimate
import RatiSLT.AnchorCoordinates

/-! # Varying just one moment up to a given degree

Read out a coefficient by signed evaluations on distinct nodes.
The weights sum to zero, so two probability laws on those nodes
can realize a positive multiple of the coefficient difference.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily
open scoped ENNReal Topology

variable {k j q : ℕ} {μ ν : Population}

theorem moment_coordinates {a : Fin q → Signal} (ha : Function.Injective a)
    (hk : 0 < k) (hq : k < q) :
    ∃ p r : ProbDist (Fin q) ℝ, (∀ i, 0 < p i) ∧ (∀ i, 0 < r i) ∧
      ∃ t > (0 : ℝ), ∀ j < q,
      p.expect (fun i => power j (a i)) - r.expect (fun i => power j (a i)) =
        if j = k then t else 0 := by
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨w, hw⟩ := Rati.Math.vandermonde_dual
    (v := fun i => (a i).val) (Subtype.val_injective.comp ha) ⟨k, hq⟩
  have he (j : ℕ) (hj : j < q) :
      ∑ i, w i * power j (a i) = if j = k then 1 else 0 := by
    simpa [power, Fin.ext_iff] using hw ⟨j, hj⟩
  have hz : ∑ i, w i = 0 := by simpa [power, hk.ne] using he 0 (hk.trans hq)
  obtain ⟨p, r, hp, hr, t, ht, h⟩ := ProbDist.realize_zero_sum hz
  refine ⟨p, r, hp, hr, t, ht, fun j hj => ?_⟩
  simp only [ProbDist.expect, ← Finset.sum_sub_distrib, ← sub_mul, h, mul_assoc,
    ← Finset.mul_sum, he j hj]
  split <;> simp

private def atoms (a : Fin q → Signal) (p : ProbDist (Fin q) ℝ) : Population :=
  ProbabilityMeasure.map (⟨p.toPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure (Fin q)) a

private theorem atoms_moment (a : Fin q → Signal) (p : ProbDist (Fin q) ℝ) (j : ℕ) :
    moment j (atoms a p) = p.expect (fun i => power j (a i)) := by
  change (∫ x, power j x ∂p.toPMF.toMeasure.map a) = _
  rw [integral_map (measurable_of_finite a).aemeasurable
    (continuous_power j).measurable.aestronglyMeasurable]
  exact ProbDist.integral_toPMF _ _

/-- With a finite degree bound, any one positive-order moment
can change while all the others stay fixed. -/
theorem isolated_moment (hk : 0 < k) (hq : k < q) :
    ∃ μ ν : Population, moment k ν < moment k μ ∧
      ∀ j < q, j ≠ k → moment j μ = moment j ν := by
  obtain ⟨a, ha, _, _⟩ := fresh_anchors q neutral neutral
  obtain ⟨p, r, _, _, t, ht, he⟩ := moment_coordinates ha hk hq
  refine ⟨atoms a p, atoms a r, ?_, fun j hj hn => ?_⟩
  · rw [← sub_pos, atoms_moment, atoms_moment, he k hq, ite_eq_left rfl]
    exact ht
  rw [← sub_eq_zero, atoms_moment, atoms_moment, he j hj, ite_eq_right hn]

end Rati.SLT.DiscountProbe.FreshPanel
