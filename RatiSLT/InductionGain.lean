/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionPartition

/-!
# What is gained and what is paid by isolating concepts?

The fit improvement is always nonnegative. So is the extra half-log
penalty. Their difference controls forecasting gain and can have either
sign. The proofs allow history-dependent routing and unused labels.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Coding

open Rati.LogicalInduction Forecast Forecast.Routing BitCost Real Finset

private theorem across (s : Router) (w : Word) {C : Finset ℕ}
    (cover : ∀ j < w.length, s (w.take j) ∈ C) (f : Word → ℝ) (g : Bool → ℝ)
    (nil : f [] = 0) (step : ∀ v b, f (v ++ [b]) = f v + g b) :
    ∑ i ∈ C, f (record s i w) = f w := by
  induction w using List.reverseRecOn with
  | nil => simp [record, nil]
  | append_singleton w b ih =>
    have here := cover w.length (by simp)
    rw [List.take_left] at here
    have prior (j : ℕ) (hj : j < w.length) : s (w.take j) ∈ C := by
      simpa only [List.take_append_of_le_length hj.le] using cover j (by simp; omega)
    rw [step, ← ih prior, ← sum_ite_eq_of_mem C (s w) (fun _ => g b) here,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [record_snoc]
    by_cases h : s w = i <;> simp [h, step]

theorem total_length (s : Router) (w : Word) :
    ∑ i ∈ used s w, ((record s i w).length : ℝ) = w.length :=
  across s w (C := used s w) (fun _ h => mem_image_of_mem _ (mem_range.mpr h))
    (fun v => v.length) (fun _ => 1) (by simp) (by simp)

theorem total_count (s : Router) (w : Word) (b : Bool) :
    ∑ i ∈ used s w, ((record s i w).count b : ℝ) = w.count b :=
  across s w (C := used s w) (fun _ h => mem_image_of_mem _ (mem_range.mpr h))
    (fun v => v.count b) (fun a => (List.count b [a] : ℝ))
    (by simp) (fun _ _ => by simp)

theorem total_score (s : Router) (w : Word) (p q : ℝ) :
    ∑ i ∈ used s w, score (record s i w) p q = score w p q := by
  simp only [score, sum_add_distrib, ← sum_mul, total_count, total_length]

theorem local_support {w : Word} {p q : ℝ} (h : Supports w p q)
    {s : Router} {i : ℕ} (hi : i ∈ used s w) : Supports (record s i w) p q := by
  have pos (b : Bool) (hb : 0 < (record s i w).count b) : 0 < w.count b := by
    have a : (0:ℝ) < w.count b := by
      rw [← total_count s]
      exact lt_of_lt_of_le (by exact_mod_cast hb : (0:ℝ) < (record s i w).count b)
        (single_le_sum (f := fun j => ((record s j w).count b : ℝ))
          (fun _ _ => by positivity) hi)
    exact_mod_cast a
  exact ⟨h.nonneg_left, h.nonneg_right, h.total, h.left ∘ pos true, h.right ∘ pos false⟩

theorem fit_improves (s : Router) (w : Word) : fit w ≤ fitted s w := by
  obtain ⟨p,q,h,e⟩ := attained w
  rw [← e, ← total_score s]
  exact sum_le_sum fun _ hi => score_le_fit (local_support h hi)

private theorem log_sum {C : Finset ℕ} {v : ℕ → ℝ} (h : ∀ i, 0 ≤ v i) :
    log ((∑ i ∈ C, v i) + 1) ≤ ∑ i ∈ C, log (v i + 1) := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C hi ih =>
    have n := sum_nonneg (s := C) fun j _ => h j
    have m := h i
    rw [sum_insert hi, sum_insert hi]
    apply le_trans _ (add_le_add le_rfl ih)
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by nlinarith [mul_nonneg m n])

theorem cost_increases (s : Router) (w : Word) : penalty w.length ≤ cost s w := by
  unfold cost penalty
  rw [← sum_div, ← total_length s]
  exact div_le_div_of_nonneg_right (log_sum (fun _ => by positivity)) (by norm_num)

end Rati.SLT.Disclosure.Coding
