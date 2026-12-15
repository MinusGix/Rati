/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.PulseRisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fresh coins with one persistent bit

At the second tick, the first report and the new report determine a
probability of storing one. At the third, only that bit and the last
report determine a probability of answering one. This covers any first
two randomized updates by taking their marginal probability of one.
Conversely the first tick can simply store its input.
-/

@[expose] public section

namespace Rati.Physics.Stream.Triple

/-- Probabilities of a one at each stage. The two draws are independent
conditional on their inputs. -/
structure Fresh where
  save : Bool → Bool → ℚ
  reply : Bool → Bool → ℚ
  save_ok : ∀ a b, 0 ≤ save a b ∧ save a b ≤ 1
  reply_ok : ∀ s c, 0 ≤ reply s c ∧ reply s c ≤ 1

namespace Fresh

def mix (x y p : ℚ) := (1 - p) * x + p * y

variable (R : Fresh)

def output (p : ℚ) (c : Bool) := mix (R.reply false c) (R.reply true c) p

def risk (x : Word) : ℚ :=
  let p := R.output (R.save x.1 x.2.1) x.2.2
  if truth x then 1 - p else p

theorem output_ok (a b c : Bool) :
    0 ≤ R.output (R.save a b) c ∧ R.output (R.save a b) c ≤ 1 := by
  obtain ⟨lo, hi⟩ := R.save_ok a b
  obtain ⟨x, x'⟩ := R.reply_ok false c
  obtain ⟨y, y'⟩ := R.reply_ok true c
  unfold output mix
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi) x) (mul_nonneg lo y)
  · linarith only [mul_le_mul_of_nonneg_left x' (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left y' lo]

theorem nonneg (x : Word) : 0 ≤ R.risk x := by
  have h := R.output_ok x.1 x.2.1 x.2.2
  unfold risk
  split
  · exact sub_nonneg.mpr h.2
  · exact h.1

/-- A deterministic reader is also available with fresh coins. -/
def deterministic (plan : Rule) : Fresh where
  save a b := if plan.save a b then 1 else 0
  reply s c := if plan.finish s c then 1 else 0
  save_ok _ _ := by split <;> simp
  reply_ok _ _ := by split <;> simp

theorem deterministic_risk (plan : Rule) (x : Word) :
    (deterministic plan).risk x = error plan.reader x := by
  rcases x with ⟨a, b, c⟩
  rw [error]
  simp only [mem_failures]
  change _ = if plan.finish (plan.save a b) c ≠ truth (a, b, c) then 1 else 0
  simp only [risk, deterministic, output, mix]
  cases h : plan.save a b <;> cases truth (a, b, c) <;> simp <;> split <;> simp_all

/-- Save the common report on agreement and a fair bit on disagreement.
Use the stored bit with probability 2 / 3 and the last report otherwise. -/
def balanced : Fresh where
  save a b := if a = b then (if a then 1 else 0) else 1 / 2
  reply s c := (if s then 2 / 3 else 0) + (if c then 1 / 3 else 0)
  save_ok a b := by cases a <;> cases b <;> norm_num
  reply_ok s c := by cases s <;> cases c <;> norm_num

theorem balanced_risk : cleanRisk balanced.risk = 0 ∧ faultRisk balanced.risk = 1 / 3 := by
  norm_num [cleanRisk, faultRisk, balanced, risk, truth, late, clean, splitPair, output, mix]

private def Between (a b c : ℚ) : Prop := (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

private theorem between_three (a b c : ℚ) :
    Between a b c ∨ Between b a c ∨ Between a c b := by
  unfold Between
  grind

/-- An affine function at the middle argument is bounded by its values
at the other two. -/
private theorem middle {a b c : ℚ} (h : Between a b c) (x y : ℚ) :
    min (mix x y a) (mix x y c) ≤ mix x y b := by
  rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;> rcases le_total x y with xy | xy
  · apply (min_le_left _ _).trans
    unfold mix
    nlinarith
  · apply (min_le_right _ _).trans
    unfold mix
    nlinarith
  · apply (min_le_right _ _).trans
    unfold mix
    nlinarith
  · apply (min_le_left _ _).trans
    unfold mix
    nlinarith

/-- Either a faulty input has error at least one third, or reducing that
error requires a compensating error on a clean input. -/
theorem tradeoff : 1 / 3 ≤ faultRisk R.risk ∨ 1 ≤ cleanRisk R.risk + faultRisk R.risk := by
  let x := cleanRisk R.risk
  let y := faultRisk R.risk
  let a := R.save false false
  let b := R.save false true
  let c := R.save true true
  have a0 : R.output a false ≤ x := clean_le R.risk false
  have a1 : R.output a true ≤ y := late_le R.risk false
  have b0 : R.output b false ≤ y := split_le R.risk false false
  have b1 : 1 - R.output b true ≤ y := split_le R.risk false true
  have c0 : 1 - R.output c false ≤ y := late_le R.risk true
  have c1 : 1 - R.output c true ≤ x := clean_le R.risk true
  change 1 / 3 ≤ y ∨ 1 ≤ x + y
  rcases between_three a b c with mid | mid | mid
  · -- The sum of the two errors on disagreement is affine in the saved probability.
    have eq (p : ℚ) : R.output p false + (1 - R.output p true) =
        mix (R.reply false false + (1 - R.reply false true))
          (R.reply true false + (1 - R.reply true true)) p := by
      unfold output mix
      ring
    have bound := middle mid (R.reply false false + (1 - R.reply false true))
      (R.reply true false + (1 - R.reply true true))
    rw [← eq, ← eq, ← eq, min_le_iff] at bound
    have lo : 0 ≤ R.output a false := (R.output_ok false false false).1
    have hi : R.output c true ≤ 1 := (R.output_ok true true true).2
    left
    rcases bound with h | h <;> linarith
  · have bound : min (R.output b true) (R.output c true) ≤ R.output a true :=
      middle mid _ _
    rcases min_le_iff.mp bound with low | low
    · left; linarith
    · right; linarith
  · have eq (p : ℚ) : 1 - R.output p false =
        mix (1 - R.reply false false) (1 - R.reply true false) p := by
      unfold output mix
      ring
    have bound := middle mid (1 - R.reply false false) (1 - R.reply true false)
    rw [← eq, ← eq, ← eq, min_le_iff] at bound
    rcases bound with low | low
    · right; linarith
    · left; linarith

end Fresh

namespace Band

variable (B : Band)

def fresh : ℚ := min (B.hi / 3) (1 - B.lo)

theorem fresh_iff (z : ℚ) :
    (∃ R : Fresh, B.Within R.risk z) ↔ B.fresh ≤ z := by
  rw [fresh, min_le_iff]
  constructor
  · rintro ⟨R, h⟩
    have x := (R.nonneg _).trans (clean_le _ false)
    have y := (R.nonneg _).trans (late_le _ false)
    by_cases high : 1 / 3 ≤ faultRisk R.risk
    · left
      linarith only [h B.hi B.ordered le_rfl, mul_nonneg (sub_nonneg.mpr B.unit) x,
        mul_le_mul_of_nonneg_left high (B.nonneg.trans B.ordered)]
    have total := R.tradeoff.resolve_left high
    have paid := h B.lo le_rfl B.ordered
    by_cases l : B.lo ≤ 1 / 2
    · left
      have hy := mul_nonneg (show 0 ≤ 1 - 2 * B.lo by linarith)
        (show 0 ≤ 1 / 3 - faultRisk R.risk by linarith)
      linarith only [paid, hy, mul_le_mul_of_nonneg_left total
        (sub_nonneg.mpr (B.ordered.trans B.unit)), B.unit, l]
    · right
      linarith only [paid, mul_nonneg (show 0 ≤ 2 * B.lo - 1 by linarith) y,
        mul_le_mul_of_nonneg_left total (sub_nonneg.mpr (B.ordered.trans B.unit))]
  · rintro (low | high)
    · exact ⟨Fresh.balanced, B.upper Fresh.balanced_risk.1.le Fresh.balanced_risk.2.le
        (by intros; linarith)⟩
    · refine ⟨Fresh.deterministic .invert, ?_⟩
      rw [show (Fresh.deterministic .invert).risk = error Rule.invert.reader from
        funext (Fresh.deterministic_risk .invert)]
      exact B.invert_bound high

end Band

end Rati.Physics.Stream.Triple
