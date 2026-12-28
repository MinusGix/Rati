/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DyadicBudget
import Rati.Learning.PrefixEvent

/-!
# Use the last check until the sample size doubles

All checks together cost at most the prescribed error budget. An
exponential tail at the checkpoints remains exponential in the number
of observations at any time.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

namespace Dyadic

variable {E A : Type*} {δ : ℝ} {n : ℕ}

/-- At positive time `n` report the result from the largest power of
two at most `n`. -/
def hold (start : A) (F : ∀ j : ℕ, (Fin (2^j) → E) → A) : Reports E A :=
  fun n w => if hn : n = 0 then start else
    F (Nat.log 2 n) (w ∘ Fin.castLE (Nat.pow_log_le_self 2 hn))

theorem hold_prefix (start : A) (F : ∀ j : ℕ, (Fin (2^j) → E) → A)
    (hn : n ≠ 0) (x : ℕ → E) :
    hold start F n (samplePrefix n x) =
      F (Nat.log 2 n) (samplePrefix (2^(Nat.log 2 n)) x) := by
  rw [hold, dite_eq_right hn]
  rfl

theorem log_tendsto : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.mpr fun j =>
    (eventually_ge_atTop (2^j)).mono fun _ hn => Nat.le_log_of_pow_le one_lt_two hn

variable [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (p : ProbDist E ℝ)

/-- Simultaneous control over every doubling time and every letter. -/
theorem simultaneous (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    p.stream.real {x | ∃ j : ℕ,
      radius E δ j ≤ dist (empirical (samplePrefix (2^j) x)).prob p.prob} ≤ δ := by
  have hs := hasSum_budget hδ.1.le
  exact (p.checks_le (sizes := fun j => 2^j) (Q := fun j w =>
    radius E δ j ≤ dist (empirical w).prob p.prob) hs.summable
    (at_check p hδ)).trans hs.tsum_eq.le

theorem hold_chance (start : A) (F : ∀ j : ℕ, (Fin (2^j) → E) → A)
    (hn : n ≠ 0) (P : A → Prop) :
    (p.iid n).chance (fun w => P (hold start F n w)) =
      (p.iid (2^(Nat.log 2 n))).chance (fun w => P (F (Nat.log 2 n) w)) := by
  rw [← prefix_chance_real,← prefix_chance_real]
  simp only [hold_prefix _ _ hn]

theorem hold_tail (start : A) {F : ∀ j : ℕ, (Fin (2^j) → E) → A}
    {P : A → Prop} {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (h : ∀ᶠ j : ℕ in atTop, (p.iid (2^j)).chance (fun w => P (F j w)) ≤ b^(2^j : ℕ)) :
    ∀ᶠ n in atTop, (p.iid n).chance (fun w => P (hold start F n w)) ≤ (Real.sqrt b)^n := by
  filter_upwards [eventually_gt_atTop 0,log_tendsto.eventually h] with n hn he
  rw [hold_chance p _ _ hn.ne' P]
  refine he.trans ?_
  have hl := (Nat.lt_pow_succ_log_self one_lt_two n).le
  rw [pow_succ,mul_comm] at hl
  refine le_trans (le_of_eq ?_) (pow_le_pow_of_le_one (Real.sqrt_nonneg b)
    (Real.sqrt_le_one.mpr hb.2.le) hl)
  rw [pow_mul,Real.sq_sqrt hb.1.le]

end Dyadic

end Rati.Learning.Classification
