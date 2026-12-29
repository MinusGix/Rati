/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MeanPrecision

/-! # Spreading a fixed budget over more people

Cubing the count while dividing the mismatch by the old count
preserves the quadratic budget exactly. The fourth-order error
of the direct estimate can become much smaller.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real
variable {N : ℕ → ℕ} {D : ℕ → ℝ}

def expandCount (N : ℕ → ℕ) (i : ℕ) := N i ^ 3

def thinMismatch (N : ℕ → ℕ) (D : ℕ → ℝ) (i : ℕ) := D i / N i

theorem expanded_budget (hn : ∀ i, 0 < N i) (D : ℕ → ℝ) (n : ℕ) :
    signBudget (expandCount N) (thinMismatch N D) n = signBudget N D n := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expandCount, thinMismatch, Nat.cast_pow]
  have h : (N i : ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
  field_simp

theorem expanded_fourth (hn : ∀ i, 0 < N i) (D : ℕ → ℝ) (n : ℕ) :
    fourthBudget (expandCount N) (thinMismatch N D) n ≤ ∑ i : Fin n, D i ^ 4 := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expandCount, thinMismatch, Nat.cast_pow]
  have h : (1 : ℝ) ≤ N i := by exact_mod_cast hn i.val
  have he : 0 < (N i : ℝ) := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ D i ^ 4 by positivity)]

theorem expanded_vanishing (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 < D i)
    (hd : Tendsto D atTop (𝓝 0)) :
    Vanishing (oneSign (expandCount N) (thinMismatch N D)) := by
  have h (i) : 0 < thinMismatch N D i := div_pos (hp i) (by exact_mod_cast hn i)
  refine ⟨.of_forall h, squeeze_zero (fun i => (h i).le) (fun i => ?_) hd⟩
  exact div_le_self (hp _).le (by exact_mod_cast hn i)

def repeatedHalving (i : ℕ) := (1 / 2 : ℝ) ^ i

theorem halving_pos (i : ℕ) : 0 < repeatedHalving i := by unfold repeatedHalving; positivity

theorem halving_limit : Tendsto repeatedHalving atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem halving_sum (n : ℕ) : ∑ i : Fin n, repeatedHalving i ^ 4 ≤ 2 := by
  have he (k : ℕ) : ∑ i : Fin k, repeatedHalving i = 2 - 2 * repeatedHalving k := by
    induction k with
    | zero => simp [repeatedHalving]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      simp only [repeatedHalving, pow_succ]
      ring
  refine le_trans (Finset.sum_le_sum (g := fun i : Fin n => repeatedHalving i) ?_) ?_
  · intro i _
    exact pow_le_of_le_one (halving_pos _).le
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) (by decide)
  rw [he]
  linarith only [halving_pos n]

theorem expanded_error (hn : ∀ i, 0 < N i) (n : ℕ) :
    meanError (expandCount N) (thinMismatch N repeatedHalving) n ≤
      4 * signScale N repeatedHalving n := by
  have h := (expanded_fourth hn _ n).trans (halving_sum n)
  have hh := one_le_sqrt.mpr (le_add_of_nonneg_right
    (signBudget_nonneg (expandCount N) (thinMismatch N repeatedHalving) n))
  have hu := meanError_le (K := 2) (h.trans (by linarith only [hh]))
  simpa only [signScale, expanded_budget hn, show (2:ℝ)+2=4 by norm_num] using hu

theorem halving_decreases : StrictAnti repeatedHalving :=
  pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1/2) (by norm_num)

theorem thinning_decreases (hn : ∀ i, 0 < N i) (h : Monotone N) :
    StrictAnti (thinMismatch N repeatedHalving) := by
  intro i j h₁
  exact (div_le_div_of_nonneg_left (halving_pos j).le
    (by exact_mod_cast hn i) (by exact_mod_cast h h₁.le : (N i : ℝ) ≤ N j)).trans_lt
      (div_lt_div_of_pos_right (halving_decreases h₁) (by exact_mod_cast hn i))

end Rati.SLT.DiscountProbe.FreshPanel
