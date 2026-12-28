/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriceRuns

/-! # Every finite truncation of the reciprocal price

The exact omitted term determines the sign of the inverse price gap.
Its size dominates every negative power of the information clock
unless the log moment itself is zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open Tube NormalBand
variable {J : ProbePlan} {C k m : ℕ} {T S : ℕ → ℝ}
variable {q : ℝ} {p : ℕ → Prop}

/-- Keep powers zero through k in the geometric expansion of
1/(log t − b), including the common factor 1/log t. -/
def priceSeries (k : ℕ) (t b : ℝ) :=
  (∑ j ∈ Finset.range (k + 1), (b / log t) ^ j) / log t

theorem priceSeries_zero (t b : ℝ) : priceSeries 0 t b = 1 / log t := by
  simp [priceSeries]

theorem priceSeries_at_zero (k : ℕ) (t : ℝ) : priceSeries k t 0 = 1 / log t := by
  simp [priceSeries, geom_sum_succ]

theorem priceSeries_one (t b : ℝ) : priceSeries 1 t b = 1 / log t + b / log t ^ 2 := by
  rw [priceSeries, geom_sum_succ', pow_one, Finset.sum_range_one, pow_zero]
  ring

theorem priceSeries_remainder (k : ℕ) (hl : 0 < log s) (b : ℝ) :
    priceSeries k s b * (log s - b) = 1 - (b / log s) ^ (k + 1) := by
  rw [priceSeries, div_mul_eq_mul_div, mul_div_assoc, sub_div, div_self hl.ne']
  exact geom_sum_mul_neg _ _

theorem priceSeries_inverse (k : ℕ) (hl : 0 < log s) (hp : 0 < priceSeries k s b) :
    log s ^ k * (b - inverseLevel s (priceSeries k s b)) =
      b ^ (k + 1) / (log s * priceSeries k s b) := by
  have he := priceSeries_remainder k hl b
  rw [div_pow] at he
  rw [inverseLevel, eq_div_iff (by positivity : log s * priceSeries k s b ≠ 0)]
  field_simp at he ⊢
  rw [pow_succ (log s)] at he
  linarith only [he]

theorem priceSeries_limit (ht : Tendsto T atTop atTop) (k : ℕ) (b : ℝ) :
    Tendsto (fun i => log (T i) * priceSeries k (T i) b) atTop (𝓝 1) := by
  have hl := tendsto_log_atTop.comp ht
  have he := hl.const_div_atTop b
  have hc : Continuous fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j := by fun_prop
  have hu := (hc.tendsto _).comp he
  simp only [geom_sum_succ, zero_mul, zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
  change 0 < log (T i) at hi
  simp only [Function.comp_apply, priceSeries, geom_sum_succ, mul_div_cancel₀ _ hi.ne']

theorem priceSeries_pos (ht : Tendsto T atTop atTop) (k : ℕ) (b : ℝ) :
    ∀ᶠ i in atTop, 0 < priceSeries k (T i) b := by
  filter_upwards [(priceSeries_limit ht k b).eventually (lt_mem_nhds zero_lt_one),
    (tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop 0)] with i hi hh
  exact pos_of_mul_pos_right hi hh.le

theorem priceSeries_error (ht : Tendsto T atTop atTop) (k : ℕ) (b : ℝ) :
    Tendsto (fun i => log (T i) ^ k *
      (b - inverseLevel (T i) (priceSeries k (T i) b))) atTop (𝓝 (b ^ (k + 1))) := by
  have he := (tendsto_const_nhds (x := b ^ (k + 1))).div (priceSeries_limit ht k b) one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [priceSeries_pos ht k b,
    (tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop 0)] with i hi hh
  exact (priceSeries_inverse k hh hi).symm

theorem power_gap {f : ℕ → ℝ} (ht : Tendsto T atTop atTop) (hq : 0 < q)
    (hb : 0 < b) (he : Tendsto (fun i => log (T i) ^ k * f i) atTop (𝓝 b)) :
    Tendsto (fun i => T i ^ q * f i) atTop atTop := by
  have hl := (isLittleO_log_rpow_rpow_atTop k hq).tendsto_div_nhds_zero.comp ht
  simp only [rpow_natCast] at hl
  have hp : ∀ᶠ i in atTop, 0 < log (T i) := (tendsto_log_atTop.comp ht).eventually
    (eventually_gt_atTop 0)
  have hh : Tendsto (fun i => log (T i) ^ k / T i ^ q) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hl, ?_⟩
    filter_upwards [hp, ht.eventually (eventually_gt_atTop 0)] with i hi hu
    exact div_pos (pow_pos hi k) (rpow_pos_of_pos hu q)
  refine (he.pos_mul_atTop hb hh.inv_tendsto_nhdsGT_zero).congr' ?_
  filter_upwards [hp] with i hi
  rw [Pi.inv_apply, inv_div]
  field_simp

theorem series_below (ht : Tendsto T atTop atTop) (hq : 0 < q) (hb : 0 < b ^ (k + 1)) :
    BelowPrice T q b (fun i => priceSeries k (T i) b) :=
  ⟨priceSeries_pos ht k b, power_gap ht hq hb (priceSeries_error ht k b)⟩

theorem series_above (ht : Tendsto T atTop atTop) (hq : 0 < q) (hb : b ^ (k + 1) < 0) :
    AbovePrice T q b (fun i => priceSeries k (T i) b) := by
  refine ⟨priceSeries_pos ht k b, power_gap (k := k) ht hq (neg_pos.mpr hb) ?_⟩
  exact (priceSeries_error ht k b).neg.congr fun i => by ring

end Rati.SLT.DiscountProbe.ProbePlan
