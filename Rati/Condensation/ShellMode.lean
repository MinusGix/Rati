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

theorem weight_peak (u : t ∈ Ioo (0 : ℝ) 1) (e : (m : ℝ) * t = k)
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
        linarith only [g,e,v]) (a _)
  induction l, p using Nat.le_induction with
  | base => exact le_rfl
  | succ j b ih =>
    refine le_trans ?_ (ih (by omega))
    apply le_of_mul_le_mul_right _ (c j)
    rw [next_weight (by omega)]
    exact mul_le_mul_of_nonneg_left (by
      have g : (k:ℝ) ≤ j := by exact_mod_cast b
      linarith only [g,e,w]) (a _)

theorem mode (u : t ∈ Ioo (0 : ℝ) 1) (e : (m : ℝ) * t = k) (h : k ≤ m) :
    1 ≤ (m + 1 : ℝ) * weight m t k := by
  have b := Finset.sum_le_sum (s := Finset.range (m+1)) (fun j l =>
    weight_peak u e h (Nat.le_of_lt_succ (Finset.mem_range.mp l)))
  rwa [total,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at b

/-- Relative to m fair bits, the density of the uniform k-th layer. -/
def factor (m k : ℕ) := (2 : ℝ)^m / m.choose k

theorem factor_pos (h : k ≤ m) : 0 < factor m k :=
  div_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos h))

theorem factor_log (u : t ∈ Ioo (0 : ℝ) 1) (e : (m : ℝ) * t = k) (h : k ≤ m) :
    log (factor m k) ≤ log (m+1 : ℝ) + k * log (2*t) + (m-k : ℝ) * log (2*(1-t)) := by
  have b : 0 < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have z : 0 < 1-t := sub_pos.mpr u.2
  have j := log_nonneg (mode u e h)
  obtain ⟨v,w⟩ := u
  rw [weight,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul b.ne' (by positivity),log_pow,log_pow,Nat.cast_sub h] at j
  rw [factor,log_div (by positivity) b.ne',log_pow,log_mul (by norm_num) v.ne',
    log_mul (by norm_num) z.ne']
  linarith only [j]

private theorem log_shift {t q k : ℝ} (u : 0 < t) (v : 0 < q) (h : 0 ≤ k) :
    k * log (2*t) ≤ k * log (2*q) + k * (t/q - 1) := by
  have e := log_le_sub_one_of_pos (div_pos u v)
  rw [log_div u.ne' v.ne'] at e
  rw [log_mul (by norm_num) u.ne',log_mul (by norm_num) v.ne']
  linarith only [mul_le_mul_of_nonneg_left e h]

def level (q : ℝ) := q * log (2*q) + (1-q) * log (2*(1-q))

def slope (q : ℝ) := log (2*q) - log (2*(1-q))

theorem factor_bound {q : ℝ} (u : q ∈ Ioo (0 : ℝ) 1) (v : 0 < k) (h : k < m) :
    log (factor m k) ≤ log (m+1 : ℝ) + m * level q + (k-m*q) * slope q +
      (k-m*q)^2 / (m*q*(1-q)) := by
  let t := (k:ℝ) / m
  have e : (0:ℝ) < m := Nat.cast_pos.mpr (v.trans h)
  have t' : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (Nat.cast_pos.mpr v) e,(div_lt_one e).mpr
    (by exact_mod_cast h)⟩
  have z := factor_log t' (mul_div_cancel₀ _ e.ne') h.le
  have a := log_shift t'.1 u.1 (Nat.cast_nonneg k)
  have b := log_shift (sub_pos.mpr t'.2) (sub_pos.mpr u.2)
    (show (0:ℝ) ≤ m - k from sub_nonneg.mpr (Nat.cast_le.mpr h.le))
  have d : k * (t/q - 1) + (m-k : ℝ) * ((1-t)/(1-q)-1) =
      (k-m*q)^2 / (m*q*(1-q)) := by
    have := u.1
    have := sub_pos.mpr u.2
    unfold t
    field_simp
    ring
  unfold level slope
  linarith only [z,a,b,d]

end Rati.Condensation.Law.Shell
