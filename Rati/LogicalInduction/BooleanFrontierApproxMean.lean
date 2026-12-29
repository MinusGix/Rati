/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontierApproxWorld

/-!
# Coupling the Boolean blocks

Take the uniform average over the first n blocks. Use the same seeds in two
worlds, one without overrides and the other with arbitrary prescribed target
bits. A bound on expected disagreement propagates through arbitrarily many
dependencies, since each equality test reads just two previous bits and only
one of nine colors copies the result. Every bit moves in its prescribed
direction by a uniform positive margin. Only finite averages are used.
-/

namespace Rati.LogicalInduction.BooleanFrontier.Approx

open Finset

variable {d : ℕ} [NeZero d]

private theorem divisor : 0 < 9 * size d := mul_pos (by norm_num) (size_pos d)

private theorem constants (r : ℚ) : (∑ _ : Seed d, r) / (9 * size d) = r := by
  have eq : (Fintype.card (Seed d) : ℚ) = 9 * size d := by
    simp [Seed, Slot, Color, size]
  rw [sum_const, card_univ, nsmul_eq_mul, eq]
  exact mul_div_cancel_left₀ _ divisor.ne'

/-- Average over the independent seeds of the first n blocks. -/
def mean : ℕ → (Seeds d → ℚ) → ℚ
  | 0, f => f default
  | n + 1, f => mean n fun s =>
    (∑ z : Seed d, f (Function.update s n z)) / (9 * size d)

theorem mean_const (n : ℕ) (r : ℚ) : mean (d := d) n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mean, constants, ih]

theorem mean_mono {n : ℕ} {f g : Seeds d → ℚ} (h : ∀ s, f s ≤ g s) :
    mean n f ≤ mean n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [mean, mean]
    exact ih fun _ => div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) divisor.le

theorem mean_add (n : ℕ) (f g : Seeds d → ℚ) :
    mean n (fun s => f s + g s) = mean n f + mean n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [mean, sum_add_distrib, add_div, ih]

theorem mean_sub (n : ℕ) (f g : Seeds d → ℚ) :
    mean n (fun s => f s - g s) = mean n f - mean n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [mean, sum_sub_distrib, sub_div, ih]

theorem mean_mul (n : ℕ) (r : ℚ) (f : Seeds d → ℚ) :
    mean n (fun s => r * f s) = r * mean n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [mean, ← mul_sum, mul_div_assoc, ih]

theorem mean_div (n : ℕ) (f : Seeds d → ℚ) (r : ℚ) :
    mean n (fun s => f s / r) = mean n f / r := by
  simp only [div_eq_inv_mul, mean_mul]

theorem mean_sum {I : Type} (n : ℕ) (t : Finset I) (f : I → Seeds d → ℚ) :
    mean n (fun s => ∑ i ∈ t, f i s) = ∑ i ∈ t, mean n (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert i t hi ih => simp only [sum_insert hi, mean_add, ih]

/-- Writing the seed for a later block leaves the past unchanged. -/
private theorem earlier (p : Policy d) (s : Seeds d) (z : Seed d)
    {n m : ℕ} (h : m ≤ n) : stage (p, Function.update s n z) m = stage (p, s) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    simp only [stage, ih (Nat.le_of_succ_le h),
      Function.update_of_ne (ne_of_lt (show m < n from h))]

/-- Expected quote in an ensemble using policy p. -/
def quote (p : Policy d) (i : Atom d) : ℚ := mean (i.1 + 1) fun s => eval (p, s) i

theorem quote_stable (p : Policy d) (i : Atom d) {n : ℕ} (hi : i.1 + 1 ≤ n) :
    mean n (fun s => eval (p, s) i) = quote p i := by
  induction hi with
  | refl => rfl
  | @step n h ih =>
    rw [mean]
    simpa only [eval, truth, earlier _ _ _ h, constants] using ih

theorem quote_unit (p : Policy d) (i : Atom d) : 0 ≤ quote p i ∧ quote p i ≤ 1 := by
  constructor
  · rw [← mean_const (d := d) (i.1+1) 0]
    exact mean_mono fun s => (bit_unit _).1
  · rw [← mean_const (d := d) (i.1+1) 1]
    exact mean_mono fun s => (bit_unit _).2


private def signal (p : Policy d) (n : ℕ) (s : Seeds d) := input (stage (p, s) n) n

/-- Condition on the first n seeds. Only the new seed is averaged inside. -/
private theorem conditional (a : Atom d → Bool) (n : ℕ) (k : Slot d) (f : Bool → Bool → ℚ) :
    mean (n+1) (fun s => f (stage (none, s) (n+1) (n, k))
      (stage (some a, s) (n+1) (n, k))) =
    mean n (fun s => (∑ z : Seed d, f (output none k z (signal none n s))
      (output (some (a (n, k))) k z (signal (some a) n s))) / (9 * size d)) := by
  rw [mean]
  apply congrArg (mean n)
  funext s
  simp only [stage, ↓reduceIte, Option.map_none, Option.map_some,
    Function.update_self, earlier _ _ _ (le_refl n), signal]

private def CostBound (a : Atom d → Bool) (n : ℕ) : Prop :=
  ∀ i, mean n (fun s => dist (stage (none, s) n i) (stage (some a, s) n i)) ≤ 5 / (7 * size d)

private theorem fresh_bounds (a : Atom d → Bool) (n : ℕ) (k : Slot d) (old : CostBound a n) :
    mean (n+1) (fun s => dist (stage (none, s) (n+1) (n, k))
      (stage (some a, s) (n+1) (n, k))) ≤ 5 / (7 * size d) ∧
    1 / (7 * size d / 2) ≤ mean (n+1) (fun s => gain (a (n, k))
      (stage (none, s) (n+1) (n, k)) (stage (some a, s) (n+1) (n, k))) := by
  let Δ := fun s => dist (signal none n s) (signal (some a) n s)
  have change : mean n Δ ≤ 10 / (7 * size d) := by
    let cost := fun i (s : Seeds d) => dist (stage (none, s) n i) (stage (some a, s) n i)
    calc
      _ ≤ mean n (fun s => cost (parents n).1 s + cost (parents n).2 s) :=
        mean_mono fun _ => dist_eq ..
      _ ≤ _ := by
        rw [mean_add]
        exact (add_le_add (old _) (old _)).trans_eq (by ring)
  have pos := size_pos d
  have paid := (le_div_iff₀' (by positivity : 0 < 7 * size d)).mp change
  have block (s : Seeds d) :=
    block_bounds k (a (n, k)) (signal none n s) (signal (some a) n s)
  rw [conditional, conditional]
  constructor
  · calc
      _ ≤ mean n (fun s => (5 + size d * Δ s) / (9 * size d)) :=
        mean_mono fun s => div_le_div_of_nonneg_right (block s).1 divisor.le
      _ ≤ _ := by
        rw [mean_div, mean_add, mean_const, mean_mul]
        apply (div_le_iff₀ divisor).mpr
        rw [show 5 / (7 * size d) * (9 * size d) = 45 / 7 by field_simp; norm_num]
        linarith only [paid]
  · calc
      _ ≤ mean n (fun s => (4 - size d * Δ s) / (9 * size d)) := by
        rw [mean_div, mean_sub, mean_const, mean_mul]
        apply (le_div_iff₀ divisor).mpr
        rw [show 1 / (7 * size d / 2) * (9 * size d) = 18 / 7 by field_simp; norm_num]
        linarith only [paid]
      _ ≤ _ := mean_mono fun s => div_le_div_of_nonneg_right (block s).2 divisor.le

private theorem cost_bound (a : Atom d → Bool) (n : ℕ) : CostBound a n := by
  induction n with
  | zero =>
    intro i
    simp only [mean, stage, dist, sub_self, abs_zero]
    exact div_nonneg (by norm_num) (mul_pos (by norm_num) (size_pos d)).le
  | succ n ih =>
    rintro ⟨i, k⟩
    by_cases e : i = n
    · subst i
      exact (fresh_bounds a n k ih).1
    rw [mean]
    simp only [stage, e, ↓reduceIte, earlier _ _ _ (le_refl n), constants]
    exact ih _

/-- The target may specify opposite directions independently for every
claim, including claims depending on each other. -/
theorem quote_gap (a : Atom d → Bool) (i : Atom d) :
    1 / (7 * size d / 2) ≤ if a i then quote (some a) i - quote none i
      else quote none i - quote (some a) i := by
  obtain ⟨n, k⟩ := i
  have h := (fresh_bounds a n k (cost_bound a n)).2
  cases e : a (n, k) <;>
    simp only [gain, e, Bool.false_eq_true, ↓reduceIte, mean_sub, quote, eval, truth] at h ⊢ <;>
    exact h

end Rati.LogicalInduction.BooleanFrontier.Approx
