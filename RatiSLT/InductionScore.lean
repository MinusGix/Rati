/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionTypical

/-!
# Exact equivalence with cumulative logarithmic loss

A gain of M nats means that every observation so far received positive
probability and the prefix loss is at least M below the coin's, with
strict inequality. The positivity guard prevents a totalized logarithm
at zero from erasing a bankruptcy.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Rati.LogicalInduction Forecast BitCost Finset

def assigned (f : Rule) (x : Forecast.Path) (n : ℕ) : ℝ :=
  mass (f (past x n)) (x n)

def saving (f : Rule) (x : Forecast.Path) (n : ℕ) : ℝ :=
  n * Real.log 2 + ∑ i ∈ range n, Real.log (assigned f x i)

def BeatsCoin (f : Rule) (x : Forecast.Path) :=
  ∀ M : ℝ, ∃ n, (∀ i < n, 0 < assigned f x i) ∧ M < saving f x n

variable {f : Rule} {x : Forecast.Path}

theorem wealth_real (f : Rule) (x : Forecast.Path) (n : ℕ) :
    (capital coin f (past x n) : ℝ) = 2^n * ∏ i ∈ range n, assigned f x i := by
  have a (b : Bool) : mass (coin []) b = 1/2 := by cases b <;> norm_num [coin, mass]
  rw [capital_past]
  push_cast
  rw [← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have e : mass (coin (past x i)) (x i) = 1/2 := a (x i)
  rw [e, assigned]
  push_cast
  ring

theorem log_wealth {n : ℕ} (ha : ∀ i < n, 0 < assigned f x i) :
    Real.log (capital coin f (past x n) : ℝ) = saving f x n := by
  have p (i) (hi : i ∈ range n) := ha i (mem_range.mp hi)
  rw [wealth_real, Real.log_mul (by positivity) (prod_pos p).ne', Real.log_pow,
    Real.log_prod (fun i hi => (p i hi).ne'), saving]

theorem beats_iff (hf : Proper f) : BeatsCoin f x ↔ Wins (capital coin f) x := by
  constructor
  · intro h M
    obtain ⟨n, ha, l⟩ := h (Real.log (max 1 (M:ℝ)))
    have hp : (0:ℝ) < capital coin f (past x n) := by
      rw [wealth_real]
      exact mul_pos (by positivity) (prod_pos fun _ hi => ha _ (mem_range.mp hi))
    rw [← log_wealth ha, Real.log_lt_log_iff (by positivity) hp] at l
    exact ⟨n, Rat.cast_lt (K := ℝ) |>.mp ((le_max_right _ _).trans_lt l)⟩
  · intro h M
    obtain ⟨N, hn⟩ := exists_nat_gt (Real.exp M)
    obtain ⟨k, hk⟩ := h N
    have q : Real.exp M < (capital coin f (past x k) : ℝ) :=
      hn.trans (by exact_mod_cast hk)
    have hp := (Real.exp_pos _).trans q
    have a (i : ℕ) (hi : i < k) : 0 < assigned f x i := by
      have b : 0 ≤ assigned f x i := Rat.cast_nonneg.mpr (mass_nonneg hf _ _)
      refine lt_of_le_of_ne b fun e => ?_
      rw [wealth_real, prod_eq_zero (mem_range.mpr hi) e.symm, mul_zero] at hp
      exact lt_irrefl _ hp
    exact ⟨k, a, by rw [← log_wealth a]; exact (Real.lt_log_iff_exp_lt hp).mpr q⟩

theorem safe_iff_score : Safe x ↔ ∀ g : Rule, Fast g → Proper g → ¬ BeatsCoin g x := by
  rw [safe_iff_prediction]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hg =>
    not_congr (beats_iff hg).symm

end Rati.SLT.Disclosure
