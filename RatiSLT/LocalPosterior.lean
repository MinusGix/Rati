/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalMass
import RatiSLT.ProductOdds

/-! # Normal approximation of the conditional direct posterior

All errors are uniform in the report g and in records with standardized
score in a fixed bounded set. The report can be selected after the
record, including a bounded decision rule or a moment up to order two.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u : ℝ}
variable {g : ℝ → ℝ}

theorem normal_bound (hz : |z| ≤ M) (hb : ∀ u, |g u| ≤ 1 + u ^ 2) :
    |∫ u, g u ∂gaussianReal z 1| ≤ 2 + M ^ 2 := by
  have hi : Integrable (fun u => u ^ 2) (gaussianReal z 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hj : Integrable (fun u => 1 + u ^ 2) (gaussianReal z 1) := (integrable_const _).add hi
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hj (ae_of_all _ fun x => hb x)).trans ?_
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul, normal_second]
  linarith only [sq_le_sq.mpr (hz.trans (le_abs_self M))]

theorem normal_floor (z : ℝ) : 1 ≤ mass z := by
  have h : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith only [Real.two_le_pi])
  exact one_le_mul_of_one_le_of_one_le h (Real.one_le_exp_iff.mpr (by positivity))

theorem report_bound (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d) (hz : |z| ≤ M)
    (hm : 2 * errorConstant M ≤ time d)
    (hg : Measurable g) (hb : ∀ u, |g u| ≤ 1 + u ^ 2) :
    |report d z g - ∫ u, g u ∂gaussianReal z 1| ≤
      2 * (3 + M ^ 2) * errorConstant M / time d := by
  let y := ∫ u, g u ∂gaussianReal z 1
  have hd' := time_pos d
  have he := evidence_bound hd ht hz
  have hp : 1 / 2 ≤ evidence d z := by
    have hh : errorConstant M / time d ≤ 1 / 2 := by
      rw [div_le_iff₀ hd']
      linarith only [hm]
    linarith only [(abs_le.mp he).1, hh, normal_floor z]
  have hy := normal_bound hz hb
  have hq : 0 < evidence d z := lt_of_lt_of_le (by norm_num) hp
  change |moment d z g / evidence d z - y| ≤ _
  rw [div_sub' hq.ne', abs_div, abs_of_pos hq, div_le_iff₀ hq]
  have ha : moment d z g - evidence d z * y =
      (moment d z g - mass z * y) + (evidence d z - mass z) * -y := by ring
  rw [ha]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg]
  have h₁ := moment_bound hd ht hz hg hb
  have h₂ := mul_le_mul he hy (abs_nonneg y) (le_trans (abs_nonneg _) he)
  have h₃ := errorConstant_nonneg M
  refine (add_le_add h₁ h₂).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hp (by positivity)))
  ring_nf
  exact le_rfl

theorem report_eq (d : ι → ℝ) (a : ι → Bool) (g : ℝ → ℝ) :
    report d (tilt d a) g = ProductModel.direct (likelihood d a) (fun x => g (root d * x)) /
      ProductModel.direct (likelihood d a) 1 := by
  have hp := div_pos (mul_pos zero_lt_two (root_pos d)) (likelihood_pos d a 0)
  rw [report, evidence, moment_eq, moment_eq, mul_div_mul_left _ _ hp.ne']
  rfl

theorem square_eq (d : ι → ℝ) (a : ι → Bool) :
    report d (tilt d a) (fun u => u ^ 2) = time d * ProductModel.directCost (likelihood d a) := by
  rw [report_eq, ProductModel.directCost]
  simp only [ProductModel.direct, mul_pow, root_sq, mul_assoc (time d), integral_const_mul]
  ring

theorem square_bound (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d)
    (a : ι → Bool) (hz : |tilt d a| ≤ M) (hm : 2 * errorConstant M ≤ time d) :
    |time d * ProductModel.directCost (likelihood d a) - (1 + tilt d a ^ 2)| ≤
      2 * (3 + M ^ 2) * errorConstant M / time d := by
  rw [← square_eq d a, ← normal_second]
  exact report_bound hd ht hz hm (by fun_prop) (fun u => by
    rw [abs_of_nonneg (sq_nonneg u)]
    exact le_add_of_nonneg_left zero_le_one)

end Rati.SLT.DiscountProbe.Local
