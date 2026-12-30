/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionPartitionTest

/-!
# Competing with a fitted probability table

The KT panel is within the total learning charge and one nat per active
concept of any table of constant rational forecasts, even one chosen in
hindsight. Zero likelihood on a prefix is treated separately.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Coding

open Rati.LogicalInduction Forecast Forecast.Routing BitCost Real Finset

def flat (p : ℚ) : Rule := fun _ => p

theorem flat_value (p : ℚ) (w : Word) :
    (capital coin (flat p) w : ℝ) = 2^w.length * (p:ℝ)^w.count true *
      (1 - (p:ℝ))^w.count false := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    have h : mass (coin w) b = 1/2 := by cases b <;> norm_num [mass, coin]
    rw [capital_snoc, h]
    push_cast
    rw [ih]
    cases b <;> simp [mass, flat, pow_succ] <;> ring

theorem flat_le {p : ℚ} {w : Word} (good : Proper (flat p))
    (pos : 0 < capital coin (flat p) w) : earnings (flat p) w ≤ fit w := by
  have h : (0:ℝ) < capital coin (flat p) w := Rat.cast_pos.mpr pos
  rw [flat_value] at h
  have a : (0:ℝ) ≤ p := Rat.cast_nonneg.mpr (good []).1
  have b : (0:ℝ) ≤ 1 - (p:ℝ) := sub_nonneg.mpr (by exact_mod_cast (good []).2)
  obtain ⟨e, f⟩ := mul_ne_zero_iff.mp h.ne'
  have g := (mul_ne_zero_iff.mp e).2
  have supports : Supports w p (1-p) := by
    refine ⟨a,b,by ring, fun c => lt_of_le_of_ne a ?_, fun c => lt_of_le_of_ne b ?_⟩
    · intro hz
      exact g (by rw [← hz, zero_pow c.ne'])
    · intro hz
      exact f (by rw [← hz, zero_pow c.ne'])
  rw [earnings, flat_value, log_mul e f, log_mul (by positivity) g,
    log_pow, log_pow, log_pow]
  exact score_le_fit supports

theorem table_le (s : Router) {p : ℕ → ℚ} (good : ∀ i, Proper (flat (p i))) {w : Word}
    (pos : 0 < capital coin (panel s (fun i => flat (p i))) w) :
    earnings (panel s (fun i => flat (p i))) w ≤ fitted s w := by
  have e := panel_factor s (fun i => flat (p i)) w (C := used s w)
    (fun _ h => mem_image_of_mem _ (mem_range.mpr h))
  rw [e] at pos
  have h (i : ℕ) (hi : i ∈ used s w) :
      0 < capital coin (flat (p i)) (record s i w) := by
    refine lt_of_le_of_ne (capital_nonneg coin_interior (good i) _) ?_
    intro hz
    exact pos.ne' (prod_eq_zero hi hz.symm)
  rw [earnings, e, Rat.cast_prod, log_prod (fun i hi => (Rat.cast_pos.mpr (h i hi)).ne')]
  exact sum_le_sum fun i hi => flat_le (good i) (h i hi)

theorem learn_table (s : Router) {p : ℕ → ℚ} (good : ∀ i, Proper (flat (p i))) {w : Word}
    (pos : 0 < capital coin (panel s (fun i => flat (p i))) w) :
    earnings (panel s (fun i => flat (p i))) w - earnings (partition s) w ≤
      cost s w + (used s w).card := by
  have a := (abs_le.mp (partition_error s w)).1
  unfold netFit at a
  linarith [table_le s good pos]

theorem cost_le (s : Router) (w : Word) : cost s w ≤ (used s w).card * penalty w.length := by
  have le (i : ℕ) (hi : i ∈ used s w) : penalty (record s i w).length ≤ penalty w.length := by
    have h : ((record s i w).length : ℝ) ≤ w.length := by
      rw [← total_length s w]
      exact single_le_sum (f := fun j => ((record s j w).length : ℝ))
        (fun _ _ => by positivity) hi
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) (add_le_add h le_rfl))
      (by norm_num)
  simpa [cost] using sum_le_sum le

end Rati.SLT.Disclosure.Coding
