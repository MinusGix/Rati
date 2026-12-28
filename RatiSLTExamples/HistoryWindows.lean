/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerSeparation

/-!
# Two windows in a retained history

For n actions, use ages at most ⌊n^(1/4)⌋ and ages above ⌊√n⌋.
Both weighted sums have logarithmic strength with weights i^(-1/2).
The gap between the windows gives uniform separation even for speeds
arbitrarily close to each other.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Filter Finset

def logSize (n : ℕ) := Real.log (n + 1 : ℕ)

def cut (n : ℕ) := n.sqrt.sqrt

def early (n : ℕ) (i : Fin n) := if i.val < cut n then exposure n i else 0

def late (n : ℕ) (i : Fin n) := if i.val < n.sqrt then 0 else exposure n i

def weights (n : ℕ) (j : Bool) := if j then late n else early n

theorem cut_le (n : ℕ) : cut n ≤ n.sqrt := Nat.sqrt_le_self _

theorem cut_sq (n : ℕ) : cut n ^ 2 ≤ n.sqrt := by rw [sq]; exact Nat.sqrt_le _

theorem logSize_atTop : Tendsto logSize atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem logSize_mono : Monotone logSize :=
  fun _ _ h => Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

theorem logSize_sqrt (n : ℕ) : logSize n ≤ 2 * logSize n.sqrt := by
  have h : (n + 1 : ℕ) ≤ n.sqrt.succ ^ 2 := Nat.lt_succ_sqrt' n
  have hh := Real.log_le_log (by positivity : 0 < ((n + 1 : ℕ) : ℝ))
    (show ((n + 1 : ℕ) : ℝ) ≤ (n.sqrt.succ : ℝ) ^ 2 by exact_mod_cast h)
  rw [Real.log_pow, Nat.cast_ofNat] at hh
  exact hh

theorem nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 2)] with n hn
  by_contra! h
  have he : n.sqrt.succ ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h _
  exact (Nat.lt_succ_sqrt' n).not_ge (he.trans hn)

theorem cut_atTop : Tendsto cut atTop atTop := nat_sqrt_atTop.comp nat_sqrt_atTop

theorem prefix_sum {m n : ℕ} (h : m ≤ n) (f : ℕ → ℝ) :
    (∑ i : Fin n, if i.val < m then f i.val else 0) = ∑ i ∈ range m, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← sum_range_add_sum_Ico _ h]
  have hl : (∑ i ∈ range m, if i < m then f i else 0) = ∑ i ∈ range m, f i :=
    sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have hu : (∑ i ∈ Ico m n, if i < m then f i else 0) = 0 :=
    sum_eq_zero fun _ hi => ite_eq_right (mem_Ico.mp hi).1.not_gt
  rw [hl, hu, add_zero]

theorem suffix_sum {m n : ℕ} (h : m ≤ n) (f : ℕ → ℝ) :
    (∑ i : Fin n, if i.val < m then 0 else f i.val) =
      (∑ i ∈ range n, f i) - ∑ i ∈ range m, f i := by
  rw [← prefix_sum h, ← Fin.sum_univ_eq_sum_range f n, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem exposure_sum (n : ℕ) :
    (∑ i ∈ range n, decay (1 / 2) (i + 1) ^ 2) = (harmonic n : ℝ) := by
  rw [← strength_cumulative, strength_critical_cumulative]

theorem early_strength (n : ℕ) : strength (early n) = harmonic (cut n) := by
  rw [strength, ← exposure_sum, ← prefix_sum ((cut_le n).trans (Nat.sqrt_le_self _))]
  exact sum_congr rfl fun i _ => by simp only [early, exposure, cumulative]; split <;> simp

theorem late_strength (n : ℕ) :
    strength (late n) = (harmonic n : ℝ) - harmonic n.sqrt := by
  rw [strength, ← exposure_sum, ← exposure_sum, ← suffix_sum (Nat.sqrt_le_self n)]
  exact sum_congr rfl fun i _ => by simp only [late, exposure, cumulative]; split <;> simp

theorem harmonic_upper (n : ℕ) : (harmonic n : ℝ) ≤ 1 + logSize n := by
  by_cases hn : n = 0
  · simp [hn, logSize, harmonic]
  refine (harmonic_le_one_add_log n).trans (add_le_add_right ?_ _)
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)

theorem early_lower (n : ℕ) : logSize n / 4 ≤ strength (early n) := by
  rw [early_strength]
  refine le_trans ?_ (log_add_one_le_harmonic _)
  change logSize n / 4 ≤ logSize (cut n)
  unfold cut
  linarith only [logSize_sqrt n, logSize_sqrt n.sqrt]

theorem late_lower {n : ℕ} (hn : 1 ≤ n) (hl : 4 ≤ logSize n) :
    logSize n / 4 ≤ strength (late n) := by
  have ht : 2 * Real.log (n.sqrt : ℝ) ≤ logSize n := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow]
    have hp : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
    have hh : n.sqrt ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le _
    exact Real.log_le_log (by positivity) (by exact_mod_cast hh.trans (Nat.le_succ n))
  have hh : logSize n ≤ harmonic n := log_add_one_le_harmonic _
  rw [late_strength]
  linarith only [hl, ht, hh, harmonic_le_one_add_log n.sqrt]

theorem total_strength (n : ℕ) : (∑ j, strength (weights n j)) ≤ (harmonic n : ℝ) := by
  rw [Fintype.sum_bool, ← strength_critical_cumulative]
  simp only [weights, ite_true, Bool.false_eq_true, ite_false, strength, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  change late n i ^ 2 + early n i ^ 2 ≤ exposure n i ^ 2
  unfold late early
  split_ifs with h h' h'
  · simp
  · simpa using sq_nonneg (exposure n i)
  · exact (h (h'.trans_le (cut_le _))).elim
  · simp

end Rati.SLT.DiscountProbe.Ages
