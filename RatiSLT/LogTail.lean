/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ModerateScore
import RatiSLT.LocalScore

/-! # Fair scores at logarithmic thresholds

Moving inward by six score units buys more than any fixed power
of log t in the lower tail probability. This slack is useful at the
critical exponent, where comparison of powers alone is inconclusive.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {b t : ℝ}

def inward (b t : ℝ) := b * Real.sqrt (Real.log t) - 6

theorem inward_cost (b : ℝ) (ht : 1 ≤ t) :
    tailCost (inward b t) =
      Real.log t * (b ^ 2 / 2) + -b * Real.sqrt (Real.log t) + (-3 / 2) := by
  unfold tailCost inward
  ring_nf
  rw [Real.sq_sqrt (Real.log_nonneg ht)]

theorem inward_valid (hb : 0 < b) :
    ∀ᶠ t in atTop, 0 ≤ inward b t ∧
      (inward b t + 3) * (2 + (inward b t + 3) ^ 2) ≤ t := by
  have hh := ((isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero).const_mul
    (b ^ 4)
  simp only [mul_zero, Real.rpow_one, Real.rpow_ofNat] at hh
  have hg := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hb
  filter_upwards [eventually_ge_atTop 1, hh.eventually (gt_mem_nhds zero_lt_one),
    hg.eventually (eventually_ge_atTop 6)] with t ht hu hv
  let y := b * Real.sqrt (Real.log t)
  change 6 ≤ y at hv
  have h : 0 ≤ y := by linarith
  have hx : 0 ≤ y - 6 := by linarith
  have hy : y ^ 4 ≤ t := by
    rw [← mul_div_assoc, div_lt_iff₀ (zero_lt_one.trans_le ht), one_mul] at hu
    unfold y
    rw [mul_pow, show 4 = 2 * (2 : ℕ) by decide, pow_mul (Real.sqrt _),
      Real.sq_sqrt (Real.log_nonneg ht)]
    exact hu.le
  refine ⟨hx, ?_⟩
  change (y - 6 + 3) * (2 + (y - 6 + 3) ^ 2) ≤ t
  calc
    _ ≤ y * y ^ 2 := mul_le_mul (by linarith) (by nlinarith) (by positivity) h
    _ ≤ y ^ 4 := by
      rw [← pow_succ', show 2 + 1 = (3 : ℕ) by decide]
      exact pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ t := hy

theorem inward_limit (hb : 0 < b) (q : ℝ) :
    Tendsto (fun t => Real.log t ^ q / t ^ (b ^ 2 / 2) * Real.exp (tailCost (inward b t)))
      atTop (𝓝 0) := by
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * q) b hb).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).mul_const (Real.exp (-3 / 2))
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hr : 0 < t := zero_lt_one.trans ht
  have hs : (Real.sqrt (Real.log t)) ^ (2 * q) = Real.log t ^ q := by
    rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_ofNat, Real.sq_sqrt (Real.log_nonneg ht.le)]
  simp only [Function.comp_apply, hs, inward_cost b ht.le, Real.exp_add]
  rw [← Real.rpow_def_of_pos hr]
  field_simp

theorem log_tail_lower (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : 0 < b) (C q : ℝ) :
    ∀ᶠ n in atTop, C * (Real.log (time (D n)) ^ q / time (D n) ^ (b ^ 2 / 2)) <
      P.real {ω | inward b (time (D n)) ^ 2 < statistic D Y n ω ^ 2} := by
  have hh := (inward_limit hb q).const_mul C
  rw [mul_zero] at hh
  have ht' : Tendsto (fun n => time (D n)) atTop atTop := time_top (n := id) ht
  filter_upwards [ht'.eventually (inward_valid hb),
    ht'.eventually (hh.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4)))] with n hn hi
  refine lt_of_lt_of_le ?_ (moderate_lower (hx n) (hd n) hn.1 hn.2)
  rw [lt_div_iff₀ (Real.exp_pos _), mul_assoc]
  exact hi

theorem log_tail_upper {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n)) (r : ℝ) :
    P.real {ω | 2 * Real.log (time (D n)) * r < statistic D Y n ω ^ 2} ≤
      2 / time (D n) ^ r := by
  refine (moderate_upper hx _).trans_eq ?_
  rw [Real.rpow_def_of_pos (time_pos _)]
  congr 2
  ring

end Rati.SLT.DiscountProbe.Local
