/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BlockTilt
import Rati.Learning.IteratedLog

/-! # From geometric blocks to the iterated logarithm

Take large blocks so the contribution of the starting point is
small. Compare both endpoints with one deterministic scale, allowing
a full unit of overshoot.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {M ε β : ℝ}
variable {c K A : ℝ}

theorem endpoint_bound (hr : 1 < r) (hε : 0 < ε) (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hk : K ≤ A ^ 2 * (r - 1)) :
    ∀ᶠ j in atTop, ∀ t : ℝ, 2 ≤ t → t ≤ K * r ^ j + 1 →
      lilScale t ≤ (1 + ε) * A * scale r j := by
  have hp := zero_lt_one.trans hr
  have hK' := zero_lt_one.trans_le hK
  have hl := (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop (mul_pos hε hK')
  have hh := block_log_top.const_mul_atTop hε
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    hh.eventually (eventually_ge_atTop (Real.log (Real.log (r + K))))] with j hj hm t ht hu
  have ht' : 1 < t := lt_of_lt_of_le (by norm_num) ht
  have hv : t ≤ (r + K) ^ (j + 1) := by
    rw [pow_succ, mul_comm]
    refine hu.trans (le_trans (b := (r + K) * r ^ j) ?_
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le
        (le_add_of_nonneg_right hK'.le) j) (by positivity)))
    linarith only [one_le_pow₀ hr.le (n := j + 1), pow_succ r j]
  have hw := Real.log_le_log (zero_lt_one.trans ht') hv
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hw
  have hy := Real.log_le_log (Real.log_pos ht') hw
  have hb : 1 < r + K := hr.trans_le (le_add_of_nonneg_right hK'.le)
  rw [Real.log_mul (by positivity) (Real.log_pos hb).ne'] at hy
  have hy' : Real.log (Real.log t) ≤ (1 + ε) * Real.log ((j : ℝ) + 1) := by
    linarith only [hy, hm]
  have hx : t ≤ (1 + ε) * A ^ 2 * width r j := by
    rw [width_eq, ← mul_assoc, mul_assoc (1 + ε)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by positivity)) (pow_nonneg hp.le _))
    linarith only [hu, hj]
  rw [lilScale, scale, Real.sqrt_le_left (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg (width_pos hr j).le
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))))]
  have hz := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j))
  refine le_trans (mul_le_mul_of_nonneg_left hy' (zero_le_two.trans ht))
    ((mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq ?_)
  ring

theorem block_parameters (hc : c ∈ Ioo (0 : ℝ) (Real.sqrt 2)) :
    ∃ β ε : ℝ, 0 < β ∧ 0 < ε ∧ (1 + 5 * ε) * β ^ 2 ≤ 2 ∧
      c * ((1 + ε) * (1 + ε)) + 2 * ((1 + ε) * ε) < (1 - 4 * ε) * β := by
  obtain ⟨b, hb, hb'⟩ := exists_between hc.2
  have hp := hc.1.trans hb
  have h₁ : b ^ 2 < 2 := (Real.lt_sqrt hp.le).mp hb'
  have h₂ : ∀ᶠ ε : ℝ in 𝓝 0, (1 + 5 * ε) * b ^ 2 < 2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using h₁)
  have h₃ : ∀ᶠ ε : ℝ in 𝓝 0,
      c * ((1 + ε) * (1 + ε)) + 2 * ((1 + ε) * ε) < (1 - 4 * ε) * b :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using hb)
  have h₄ : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨ε, hε, he, hh⟩ := (h₄.and ((h₂.and h₃).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨b, ε, hp, hε, he.le, hh⟩

theorem block_ratio (hε : 0 < ε) :
    ∃ r : ℝ, 1 < r ∧ 1 ≤ ε ^ 2 * (r - 1) ∧ r ≤ (1 + ε) ^ 2 * (r - 1) := by
  let r := 1 + (ε ^ 2)⁻¹
  have hp : 1 < r := lt_add_of_pos_right _ (by positivity)
  have he : ε ^ 2 * (r - 1) = 1 := by
    rw [show r - 1 = (ε ^ 2)⁻¹ by unfold r; ring, mul_inv_cancel₀ (by positivity)]
  exact ⟨r, hp, he.ge, by linarith only [he, mul_nonneg hε.le (sub_nonneg.mpr hp.le)]⟩

theorem endpoint_gap (hr : 1 < r) (hε : 0 < ε) (hc : 0 < c)
    (h₁ : 1 ≤ ε ^ 2 * (r - 1)) (h₂ : r ≤ (1 + ε) ^ 2 * (r - 1))
    (hg : c * ((1 + ε) * (1 + ε)) + 2 * ((1 + ε) * ε) < (1 - 4 * ε) * β) :
    ∀ᶠ j in atTop, ∀ t t' : ℝ, 2 ≤ t → t ≤ r ^ j + 1 → 2 ≤ t' → t' ≤ r ^ (j + 1) + 1 →
      c * lilScale t' + 2 * lilScale t < (1 - 4 * ε) * β * scale r j := by
  filter_upwards [endpoint_bound hr hε le_rfl hε.le h₁,
    endpoint_bound hr hε hr.le (by positivity) h₂, block_log_top.eventually
      (eventually_gt_atTop 0)] with j hx hy hl t t' ht hu ht' hu'
  have hi := hx t ht (by rwa [one_mul])
  have hj := hy t' ht' (by rwa [pow_succ'] at hu')
  have hp : 0 < scale r j := Real.sqrt_pos.mpr (mul_pos (width_pos hr _) hl)
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hj hc.le)
    (mul_le_mul_of_nonneg_left hi zero_le_two)) ?_
  rw [← mul_assoc c _ (scale r j), ← mul_assoc 2 _ (scale r j), ← add_mul]
  exact mul_lt_mul_of_pos_right hg hp

end Rati.SLT.DiscountProbe.ProbePlan
