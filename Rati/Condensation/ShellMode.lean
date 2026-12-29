/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductScores

/-!
# A lower bound on a binomial layer at its own frequency

Use the ratio of consecutive terms. A mode of a probability
distribution on m+1 values has mass at least 1/(m+1).
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

variable {m k l : ℕ}

def weight (m : ℕ) (t : ℝ) (k : ℕ) := m.choose k * t^k * (1-t)^(m-k)

variable {t : ℝ}

theorem total (m : ℕ) (t : ℝ) : ∑ k ∈ Finset.range (m + 1), weight m t k = 1 := by
  have v := add_pow t (1-t) m
  rw [add_sub_cancel,one_pow] at v
  rw [v]
  exact Finset.sum_congr rfl fun i _ => by unfold weight; ring

theorem next_weight (b : k < m) (t : ℝ) :
    weight m t (k+1) * ((k+1 : ℝ) * (1-t)) =
      weight m t k * (((m : ℝ)-k) * t) := by
  have e := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_succ_right_eq m k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub b.le] at e
  unfold weight
  rw [pow_succ,show m - k = m - (k+1) + 1 by omega,pow_succ]
  linear_combination (t^k * t * (1-t)^(m-(k+1)) * (1-t)) * e

theorem peak_of_interval (u : t ∈ Ioo (0 : ℝ) 1)
    (lo : k ≤ (m + 1 : ℝ) * t) (hi : (m + 1 : ℝ) * t ≤ k + 1)
    (h : k ≤ m) (d : l ≤ m) : weight m t l ≤ weight m t k := by
  obtain ⟨v,w⟩ := u
  have a (j : ℕ) : 0 ≤ weight m t j := by
    unfold weight
    have := sub_pos.mpr w
    positivity
  have c (j : ℕ) : 0 < (j+1 : ℝ) * (1-t) := mul_pos (by positivity) (sub_pos.mpr w)
  rcases le_total l k with p|p
  · induction p using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j b ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (c j)
      rw [next_weight (by omega)]
      exact mul_le_mul_of_nonneg_left (by
        have g : (j:ℝ) + 1 ≤ k := by exact_mod_cast b
        linarith only [g,lo]) (a _)
  induction l, p using Nat.le_induction with
  | base => exact le_rfl
  | succ j b ih =>
    refine le_trans ?_ (ih (by omega))
    apply le_of_mul_le_mul_right _ (c j)
    rw [next_weight (by omega)]
    exact mul_le_mul_of_nonneg_left (by
      have g : (k:ℝ) ≤ j := by exact_mod_cast b
      linarith only [g,hi]) (a _)

theorem weight_peak (u : t ∈ Ioo (0 : ℝ) 1) (e : (m : ℝ) * t = k)
    (h : k ≤ m) (d : l ≤ m) : weight m t l ≤ weight m t k :=
  peak_of_interval u (by linarith only [u.1,e]) (by linarith only [u.2,e]) h d

theorem interval_mode (u : t ∈ Ioo (0 : ℝ) 1)
    (lo : k ≤ (m + 1 : ℝ) * t) (hi : (m + 1 : ℝ) * t ≤ k + 1) (h : k ≤ m) :
    1 ≤ (m + 1 : ℝ) * weight m t k := by
  have b := Finset.sum_le_sum (s := Finset.range (m+1)) (fun j l =>
    peak_of_interval u lo hi h (Nat.le_of_lt_succ (Finset.mem_range.mp l)))
  rwa [total,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at b

theorem mode (u : t ∈ Ioo (0 : ℝ) 1) (e : (m : ℝ) * t = k) (h : k ≤ m) :
    1 ≤ (m + 1 : ℝ) * weight m t k :=
  interval_mode u (by linarith only [u.1,e]) (by linarith only [u.2,e]) h

/-- Relative to m fair bits, the density of the uniform k-th layer. -/
def factor (m k : ℕ) := (2 : ℝ)^m / m.choose k

theorem factor_pos (h : k ≤ m) : 0 < factor m k :=
  div_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos h))

theorem factor_of_mode (u : t ∈ Ioo (0 : ℝ) 1) (h : k ≤ m)
    (a : 1 ≤ (m + 1 : ℝ) * weight m t k) :
    log (factor m k) ≤ log (m+1 : ℝ) + k * log (2*t) + (m-k : ℝ) * log (2*(1-t)) := by
  have b : 0 < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have z : 0 < 1-t := sub_pos.mpr u.2
  have j := log_nonneg a
  obtain ⟨v,w⟩ := u
  rw [weight,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul b.ne' (by positivity),log_pow,log_pow,Nat.cast_sub h] at j
  rw [factor,log_div (by positivity) b.ne',log_pow,log_mul (by norm_num) v.ne',
    log_mul (by norm_num) z.ne']
  linarith only [j]

theorem factor_log (u : t ∈ Ioo (0 : ℝ) 1) (e : (m : ℝ) * t = k) (h : k ≤ m) :
    log (factor m k) ≤ log (m+1 : ℝ) + k * log (2*t) + (m-k : ℝ) * log (2*(1-t)) :=
  factor_of_mode u h (mode u e h)

private theorem log_shift {t q k : ℝ} (u : 0 < t) (v : 0 < q) (h : 0 ≤ k) :
    k * log (2*t) ≤ k * log (2*q) + k * (t/q - 1) := by
  have e := log_le_sub_one_of_pos (div_pos u v)
  rw [log_div u.ne' v.ne'] at e
  rw [log_mul (by norm_num) u.ne',log_mul (by norm_num) v.ne']
  linarith only [mul_le_mul_of_nonneg_left e h]

def level (q : ℝ) := q * log (2*q) + (1-q) * log (2*(1-q))

def slope (q : ℝ) := log (2*q) - log (2*(1-q))

/-- The quadratic remainder for the log likelihood of a biased coin.
It includes both endpoint frequencies by the convention log 0 = 0. -/
theorem level_bound {q t : ℝ} (u : q ∈ Ioo (0 : ℝ) 1) (v : t ∈ Icc (0 : ℝ) 1) :
    level t ≤ level q + (t-q) * slope q + (t-q)^2 / (q*(1-q)) := by
  have shift {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
      x * log (2*x) ≤ x * log (2*y) + x * (x/y - 1) := by
    rcases hx.eq_or_lt with e|h
    · simp [← e]
    exact log_shift h hy hx
  have hh : t * (t/q - 1) + (1-t) * ((1-t)/(1-q)-1) = (t-q)^2 / (q*(1-q)) := by
    have := u.1
    have := sub_pos.mpr u.2
    field_simp
    ring
  unfold level slope
  linarith only [shift v.1 u.1,shift (sub_nonneg.mpr v.2) (sub_pos.mpr u.2),hh]

theorem scaled_level {q t a : ℝ} (u : q ∈ Ioo (0 : ℝ) 1) (v : t ∈ Icc (0 : ℝ) 1)
    (e : 0 < a) : a * level t ≤ a * level q + (a*t-a*q) * slope q +
      (a*t-a*q)^2 / (a*q*(1-q)) := by
  have hl := mul_le_mul_of_nonneg_left (level_bound u v) e.le
  rw [mul_add,mul_add,← mul_assoc _ _ (slope q),mul_sub] at hl
  refine hl.trans_eq ?_
  congr 1
  have := u.1
  have := sub_pos.mpr u.2
  rw [← mul_sub,mul_pow]
  field_simp

theorem factor_bound {q : ℝ} (u : q ∈ Ioo (0 : ℝ) 1) (v : 0 < k) (h : k < m) :
    log (factor m k) ≤ log (m+1 : ℝ) + m * level q + (k-m*q) * slope q +
      (k-m*q)^2 / (m*q*(1-q)) := by
  let t := (k:ℝ) / m
  have e : (0:ℝ) < m := Nat.cast_pos.mpr (v.trans h)
  have t' : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (Nat.cast_pos.mpr v) e,(div_lt_one e).mpr
    (by exact_mod_cast h)⟩
  have z := factor_log t' (mul_div_cancel₀ _ e.ne') h.le
  have a := scaled_level u (Ioo_subset_Icc_self t') e
  rw [show (m:ℝ) * t = k from mul_div_cancel₀ _ e.ne'] at a
  unfold level at a
  rw [mul_add,← mul_assoc,← mul_assoc (m:ℝ) (1-t),mul_sub,mul_one,
    show (m:ℝ) * t = k from mul_div_cancel₀ _ e.ne'] at a
  unfold level
  linarith only [z,a]

end Rati.Condensation.Law.Shell
