/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeBet
import RatiSLT.ProbeBlock
import RatiSLT.ScoreRemainder

/-! # Turning a loss of capital into a large score increment

The central tilt is positive. Its two neighbors are at relative
distance ε. Close to the central tilt, a cubic estimate for tanh
recovers the score under the fair law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {M ε β : ℝ}

structure TiltBudget (j : ℕ) (M u ε : ℝ) : Prop where
  pos : 0 < u
  margin : 0 < ε
  width : 1 ≤ M
  excess : 1 ≤ ε * M
  cubic : (M + 3) * u ^ 2 ≤ ε * M
  neighbors : Real.log 4 ≤ M * (ε * u) ^ 2
  affordable : (1 + 5 * ε) * (M * u ^ 2) ≤ 2 * Real.log ((j : ℝ) + 1)

theorem TiltBudget.capital (ht : TiltBudget j M u ε) (hb : H.Bounded)
    (hl : l < r) (he : r - l = M) :
    Capital (fun n a => H.law 0 n a) ((H.block l r).bet j u (ε * u)) := by
  refine bet_fair _ _ _ _ _ fun n a =>
    bet_nonneg ht.pos.le (mul_pos ht.margin ht.pos) ht.width
      ((hb.block_upper hl a).trans_eq (by rw [he])) ht.neighbors ?_
  linarith only [ht.affordable, mul_le_mul_of_nonneg_right ht.excess (sq_nonneg u)]

theorem TiltBudget.excursion (ht : TiltBudget j M u ε) (hb : H.Bounded) {a : Row n}
    (h₁ : M - 1 ≤ H.info n a) (h₂ : H.info n a ≤ M + 1)
    (h : H.bet j u (ε * u) n a < 1) :
    (1 - 4 * ε) * M * u ≤ H.residual 0 n a := by
  have hs := (abs_le.mp (loss_residual h (mul_pos ht.margin ht.pos) ht.width h₂ ht.neighbors)).1
  have he := (abs_le.mp (Local.score_remainder (hb.probes_le a) a u)).2
  rw [abs_of_pos ht.pos] at he
  change H.residual u n a - H.residual 0 n a + (2 + H.info n a) * u ≤
    (2 + (2 + H.info n a) * u ^ 2) * u at he
  have hk : (2 + H.info n a) * u ^ 2 ≤ ε * M :=
    (mul_le_mul_of_nonneg_right (by linarith only [h₂]) (sq_nonneg _)).trans ht.cubic
  linarith only [he, hs, mul_le_mul_of_nonneg_right hk ht.pos.le,
    mul_le_mul_of_nonneg_right ht.excess ht.pos.le, mul_le_mul_of_nonneg_right h₁ ht.pos.le]

def width (r : ℝ) (j : ℕ) := r ^ (j + 1) - r ^ j

def scale (r : ℝ) (j : ℕ) := Real.sqrt (width r j * Real.log ((j : ℝ) + 1))

def tiltSize (r β : ℝ) (j : ℕ) := β * Real.sqrt (Real.log ((j : ℝ) + 1) / width r j)

theorem width_eq (r : ℝ) (j : ℕ) : width r j = (r - 1) * r ^ j := by
  rw [width, pow_succ]
  ring

theorem width_pos (hr : 1 < r) (j : ℕ) : 0 < width r j := by
  rw [width_eq]
  exact mul_pos (sub_pos.mpr hr) (pow_pos (zero_lt_one.trans hr) _)

theorem tiltSize_sq (hr : 1 < r) (β : ℝ) (j : ℕ) :
    width r j * tiltSize r β j ^ 2 = β ^ 2 * Real.log ((j : ℝ) + 1) := by
  have hp := width_pos hr j
  have hl := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j))
  rw [tiltSize, mul_pow, Real.sq_sqrt (div_nonneg hl hp.le), mul_left_comm, mul_div_cancel₀ _
    hp.ne']

theorem tiltSize_scale (hr : 1 < r) (β : ℝ) (j : ℕ) :
    width r j * tiltSize r β j = β * scale r j := by
  have hp := width_pos hr j
  rw [tiltSize, scale, Real.sqrt_mul hp.le, Real.sqrt_div' _ hp.le, mul_left_comm]
  have hh := Real.sqrt_pos.mpr hp
  congr 1
  field_simp
  simp only [Real.sq_sqrt hp.le]
  exact mul_comm _ _

theorem width_top (hr : 1 < r) : Tendsto (width r) atTop atTop := by
  simpa only [← width_eq] using
    (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop (sub_pos.mpr hr)

theorem block_log_top :
    Tendsto (fun j : ℕ => Real.log ((j : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem tiltSize_zero (hr : 1 < r) (β : ℝ) :
    Tendsto (tiltSize r β) atTop (𝓝 0) := by
  have hl : Tendsto (fun j : ℕ => Real.log ((j : ℝ) + 1) / width r j) atTop (𝓝 0) := by
    have he := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 hr)).div_const (r - 1)
    simp only [pow_one, pow_zero, add_zero, zero_div] at he
    refine squeeze_zero_norm' ?_ he
    filter_upwards with j
    have hp := width_pos hr j
    have hj := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hj hp.le), ← add_div, div_div]
    rw [mul_comm, ← width_eq]
    exact div_le_div_of_nonneg_right (Real.log_le_self (by positivity)) hp.le
  have hh := hl.sqrt.const_mul β
  rw [Real.sqrt_zero, mul_zero] at hh
  exact hh

theorem eventual_budget (hr : 1 < r) (hβ : 0 < β) (hε : 0 < ε)
    (hc : (1 + 5 * ε) * β ^ 2 ≤ 2) :
    ∀ᶠ j in atTop, TiltBudget j (width r j) (tiltSize r β j) ε := by
  have hs := (tiltSize_zero hr β).pow 2
  norm_num only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hs
  have hl := block_log_top.const_mul_atTop (mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hβ))
  filter_upwards [(width_top hr).eventually (eventually_ge_atTop 3),
    ((width_top hr).const_mul_atTop hε).eventually (eventually_ge_atTop 1),
    hs.eventually (ge_mem_nhds (half_pos hε)), block_log_top.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_ge_atTop (Real.log 4))] with j hw hm hu hj hh
  have hp := width_pos hr j
  refine ⟨mul_pos hβ (Real.sqrt_pos.mpr (div_pos hj hp)), hε, by linarith only [hw], hm,
    ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (show width r j + 3 ≤ 2 * width r j by
      linarith only [hw]) (sq_nonneg (tiltSize r β j)), mul_le_mul_of_nonneg_left hu hp.le]
  · rw [mul_pow, mul_left_comm, tiltSize_sq hr, ← mul_assoc]
    exact hh
  rw [tiltSize_sq hr, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hj.le

end Rati.SLT.DiscountProbe.ProbePlan
