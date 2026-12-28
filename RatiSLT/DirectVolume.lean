/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCutoff
import RatiSLT.MovingKernel
import RatiSLT.ProductAtom
import SLT.VolumeScaling.WeightedMonomial

/-! # Direct alternatives at the zero signal

A uniform reward prior on [-1, 1] has unnormalized mass 1/z, so
an atom of mass r/z gives the model odds r to one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology
open ProductModel

variable {r p : ℝ} {F : ℝ → ℝ}

def directPrior (r : ℝ) : Measure ℝ := ENNReal.ofReal (2 * r)⁻¹ • volume

def localLoss (x : ℝ) := x ^ 2 / 2

theorem directPrior_finite (r : ℝ) : directPrior r ProductModel.unitInterval ≠ ⊤ := by
  rw [directPrior, smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_ne_top

theorem direct_volume (hr : 0 < r) :
    HasLLCOn (directPrior r) ProductModel.unitInterval localLoss (1 / 2) 1
      (2 ^ (1 / 2 : ℝ) / r) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have he := sublevelVol_abs_rpow_withDensity_Icc (p := 2) zero_lt_two (h := 0) le_rfl
    (ε := 2 * t) (by linarith [ht.1]) (by linarith [ht.2])
  simp only [Real.rpow_zero, ENNReal.ofReal_one, Real.rpow_two,
    sq_abs, zero_add, div_one] at he
  rw [show (fun _ : ℝ => (1 : ℝ≥0∞)) = (1 : ℝ → ℝ≥0∞) from rfl, withDensity_one] at he
  have hs : {x | localLoss x ≤ t} = {x : ℝ | x ^ 2 ≤ 2 * t} := by
    ext x
    simp only [localLoss, mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  change 2 ^ (1 / 2 : ℝ) / r =
    sublevelVol (directPrior r) ProductModel.unitInterval localLoss t / llcScale (1 / 2) 1 t
  rw [sublevelVol, directPrior, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), hs]
  change _ = ((2 * r)⁻¹ * sublevelVol volume ProductModel.unitInterval (fun x => x ^ 2) (2 * t)) / _
  rw [he, llcScale, sub_self, Real.rpow_zero, mul_one, Real.mul_rpow zero_le_two ht.1.le]
  have h := ht.1
  field_simp

/-- The cost is zero on the atom. Setting p = 0 counts the direct slab. -/
def directMoment (r p : ℝ) (F : ℝ → ℝ) :=
  direct F (fun x => |x| ^ p) / (r * F 0 + direct F 1)

theorem directMoment_zero (r : ℝ) (F : ℝ → ℝ) : directMoment r 0 F = slab r F := by
  simp [directMoment, slab, Pi.one_def]

theorem directMoment_two (r : ℝ) (F : ℝ → ℝ) :
    directMoment r 2 F = withNull r 0 F := by
  simp [directMoment, withNull, mixture, Pi.one_def]

private theorem scaled (p : ℝ) (x : ℝ) :
    2 ^ (p / 2) * localLoss x ^ (p / 2) = |x| ^ p := by
  rw [← Real.mul_rpow zero_le_two (show 0 ≤ localLoss x by unfold localLoss; positivity),
    localLoss, mul_div_cancel₀ _ (by norm_num), ← sq_abs x, ← Real.rpow_two,
    ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (by norm_num)]

theorem directMoment_prior {z : ℝ} (hz : 0 < z) (r p : ℝ) (hf : 0 < F 0) :
    directMoment r p F = 2 ^ (p / 2) *
      Spike.movingCost (directPrior z) (weightedPrior (directPrior z)
        (fun x => localLoss x ^ (p / 2))) ProductModel.unitInterval (r / z)
        (fun x => F x / F 0) := by
  have hK : Measurable localLoss := by unfold localLoss; fun_prop
  have hn (x : ℝ) : 0 ≤ localLoss x ^ (p / 2) := by unfold localLoss; positivity
  have he : (∫ x in ProductModel.unitInterval, |x| ^ p * F x) =
      2 ^ (p / 2) * ∫ x in ProductModel.unitInterval, localLoss x ^ (p / 2) * F x := by
    simp_rw [← scaled p, mul_assoc, integral_const_mul]
  rw [directMoment, direct, direct, he, Spike.movingCost, weightedPrior, integral_div, integral_div,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (hK.pow_const (p / 2)).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Icc]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, Pi.one_apply, one_mul]
  rw [directPrior, Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul]
  rw [show r / z + (2 * z)⁻¹ * (∫ x in ProductModel.unitInterval, F x) / F 0 =
    (r * F 0 + (∫ x in ProductModel.unitInterval, F x) / 2) / (z * F 0) by field_simp,
    div_div_eq_mul_div, ← mul_div_assoc]
  congr 1
  field_simp

theorem localLoss_measurable : Measurable localLoss := by unfold localLoss; fun_prop

theorem localLoss_nonneg (x : ℝ) : 0 ≤ localLoss x := by unfold localLoss; positivity

theorem localLoss_finite {p : ℝ} (hp : 0 ≤ p) :
    weightedPrior (directPrior 1) (fun x => localLoss x ^ p) ProductModel.unitInterval ≠ ⊤ := by
  refine weightedPrior_finite (c := (1 : ℝ) ^ p) measurableSet_Icc (directPrior_finite 1)
    (fun x hx => Real.rpow_le_rpow (localLoss_nonneg _) ?_ hp)
  have hh : |x| ≤ 1 := abs_le.mpr hx
  unfold localLoss
  nlinarith only [sq_le_sq.mpr (by simpa using hh : |x| ≤ |(1 : ℝ)|)]

end Rati.SLT.DiscountProbe.Atom
