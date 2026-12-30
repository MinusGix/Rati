/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastHierarchy

/-!
# One path witnessing every prefix lower bound

Compare two causal forecasts f and g. Release true just when f quotes
strictly below g, including when g depends on all previous releases.
The entire history is uniquely determined. At every date f assigns no
more likelihood than g to this history. If both forecasts are fast,
another fast rule is correct every day.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

def against (f g : Rule) (w : Word) : Bool := decide (f w < g w)

def Reflects (x : Path) (f g : Rule) : Prop :=
  ∀ n, x n = true ↔ f (past x n) < g (past x n)

variable {x : Path} {f g : Rule}

theorem fast_against (hf : Fast f) (hg : Fast g) : Fast (against f g) := by
  refine ((hg.le hf).choose (Fast.const false) (Fast.const true)).congr fun w => ?_
  by_cases h : g w ≤ f w
  · simp [against, h, not_lt.mpr h]
  · simp [against, h, lt_of_not_ge h]

theorem reflects_follow (f g : Rule) : Reflects (follow (against f g)) f g := by
  intro n
  rw [← follow_step (against f g) n, against, decide_eq_true_eq]

theorem Reflects.response (h : Reflects x f g) (n : ℕ) :
    against f g (past x n) = x n := by
  simp [against, ← h n]

theorem Reflects.unique (h : Reflects x f g) : x = follow (against f g) := by
  have eq (n : ℕ) : past x n = trace (against f g) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [past_succ, ← h.response, ih]; rfl
  funext n
  rw [← h.response, eq]
  rfl

theorem Reflects.unsafe (h : Reflects x f g) (hf : Fast f) (hg : Fast g) : ¬ Safe x :=
  predictable_unsafe (fast_against hf hg) h.response

theorem Reflects.compare (h : Reflects x f g) (hf : Proper f) (n : ℕ) :
    capital coin f (past x n) ≤ capital coin g (past x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have small : mass (f (past x n)) (x n) ≤ mass (g (past x n)) (x n) := by
      by_cases e : x n
      · simpa [mass, e] using ((h n).mp e).le
      · have l := le_of_not_gt (mt (h n).mpr e)
        simp only [mass, ite_eq_right e]
        exact sub_le_sub_left l _
    rw [past_succ, capital_snoc, capital_snoc]
    exact mul_le_mul ih (div_le_div_of_nonneg_right small (mass_pos coin_interior _ _).le)
      (div_nonneg (mass_nonneg hf _ _) (mass_pos coin_interior _ _).le)
      ((capital_nonneg coin_interior hf _).trans ih)

/-- No causal learner can beat any given benchmark strictly on every
sequence, even if the learner has unlimited processing time. When the
pair is fast, the witness has a fast, perfect next-bit rule. -/
theorem matching_path (hf : Proper f) (g : Rule) :
    ∃ x, Reflects x f g ∧ ∀ n, capital coin f (past x n) ≤ capital coin g (past x n) :=
  ⟨_, reflects_follow f g, (reflects_follow f g).compare hf⟩

end Rati.LogicalInduction.Forecast
