/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordBlock
import RatiSLT.GuardPrice

/-! # How many choices must we vary?

A logarithmic number of choices suffices. This gives a power bound
on the number of completions in the observed block. The power is
proportional to the exponent of the reward loss.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {b k : ℝ} {U : ℕ → Ω → ℝ}
variable {n : ℕ}

def blockSlope (p : ℝ) := p / 4 / (-Real.log actionCap)

def roundingSize (D : Design) (p : ℝ) (n : ℕ) :=
  min n ⌈blockSlope p * Real.log (time (D n))⌉₊

def freeChoices (D : Design) (p : ℝ) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb (show roundingSize D p n ≤ n from min_le_left _ _))

theorem freeChoices_card (D : Design) (p : ℝ) (n : ℕ) :
    (freeChoices D p n).card = roundingSize D p n := by
  rw [freeChoices, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem blockSlope_pos (hp : 0 < p) : 0 < blockSlope p :=
  div_pos (by positivity) (neg_pos.mpr (Real.log_neg actionCap_mem.1 actionCap_mem.2))

theorem completions_bound (D : Design) (hp : 0 < p) (n : ℕ) :
    (Fintype.card (↥(freeChoices D p n) → Bool) : ℝ) <
      2 * time (D n) ^ (Real.log 2 * blockSlope p) := by
  have hi : 1 < time (D n) := by unfold time; linarith only [strength_nonneg (D n)]
  have ht := time_pos (D n)
  have hh := mul_pos (blockSlope_pos hp) (Real.log_pos hi)
  have he : (roundingSize D p n : ℝ) < blockSlope p * Real.log (time (D n)) + 1 := by
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans_lt (Nat.ceil_lt_add_one hh.le)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, freeChoices_card,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_mul two_ne_zero (by positivity), Real.log_rpow ht]
  linarith only [mul_lt_mul_of_pos_right he (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

theorem information_time_bound (hd : ∀ i, |D n i| ≤ 1) (hn : 1 ≤ n) :
    time (D n) ≤ 3 * (n : ℝ) := by
  have he : strength (D n) ≤ ∑ _ : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at he
  unfold time
  linarith only [he, h₁]

theorem roundingSize_eq (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (p : ℝ) :
    ∀ᶠ n in atTop, roundingSize D p n = ⌈blockSlope p * Real.log (time (D n))⌉₊ := by
  have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (time_top (n := id) ht)).const_mul (blockSlope p)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    eventually_ge_atTop 1] with n hn hi
  apply min_eq_right
  rw [Nat.ceil_le]
  simp only [Function.comp_apply, id_eq, ← mul_div_assoc] at hn
  rw [div_lt_iff₀ (time_pos _)] at hn
  linarith only [hn, information_time_bound (hd n) hi]

theorem roundingSize_error (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (p : ℝ) :
    ∀ᶠ n in atTop, actionCap ^ roundingSize D p n ≤ 1 / time (D n) ^ (p / 4) := by
  obtain ⟨ha, hb⟩ := actionCap_mem
  have hq := Real.log_neg ha hb
  filter_upwards [roundingSize_eq hd ht p] with n hn
  have ht' := time_pos (D n)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv,
    Real.log_rpow ht', hn]
  refine (mul_le_mul_of_nonpos_right (Nat.le_ceil _) hq.le).trans_eq ?_
  unfold blockSlope
  field_simp [hq.ne]

end Rati.SLT.DiscountProbe.Local
