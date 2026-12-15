/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.PulseLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ambiguity about whether a report was wrong

The probability of exactly one wrong report lies in an interval. Inside
each of the clean and faulty classes the law is unrestricted. A lottery
is drawn independently of the input, with the chosen program fixed for
all three ticks. Its seed is hidden from the choice of input.
-/

@[expose] public section

namespace Rati.Physics.Stream.Triple

/-- A rational interval for the probability of one wrong report. -/
structure Band where
  lo : ℚ
  hi : ℚ
  nonneg : 0 ≤ lo
  ordered : lo ≤ hi
  unit : hi ≤ 1

def cleanRisk (L : Word → ℚ) : ℚ := max (L (clean false)) (L (clean true))

def faultRisk (L : Word → ℚ) : ℚ :=
  max (max (L (late false)) (L (late true)))
    (max (max (L (splitPair false false)) (L (splitPair false true)))
      (max (L (splitPair true false)) (L (splitPair true true))))

theorem clean_le (L : Word → ℚ) (b : Bool) : L (clean b) ≤ cleanRisk L := by
  unfold cleanRisk
  cases b <;> simp

theorem late_le (L : Word → ℚ) (b : Bool) : L (late b) ≤ faultRisk L := by
  apply le_trans _ (le_max_left _ _)
  cases b <;> simp

theorem split_le (L : Word → ℚ) (a c : Bool) : L (splitPair a c) ≤ faultRisk L := by
  apply le_trans _ (le_max_right _ _)
  cases a <;> cases c <;> simp

/-- The worst conditional loss in each class is attainable by concentrating
that class's mass on a single word. -/
def Band.Within (B : Band) (L : Word → ℚ) (z : ℚ) : Prop :=
  ∀ q, B.lo ≤ q → q ≤ B.hi → (1 - q) * cleanRisk L + q * faultRisk L ≤ z

namespace Band

variable (B : Band)

theorem upper {L : Word → ℚ} {x y z : ℚ}
    (hx : cleanRisk L ≤ x) (hy : faultRisk L ≤ y)
    (bound : ∀ q : ℚ, B.lo ≤ q → q ≤ B.hi → (1 - q) * x + q * y ≤ z) :
    B.Within L z := by
  intro q l h
  have q0 := B.nonneg.trans l
  have q1 := h.trans B.unit
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr q1))
    (mul_le_mul_of_nonneg_left hy q0)).trans (bound q l h)

theorem invert_bound {z : ℚ} (h : 1 - B.lo ≤ z) :
    B.Within (error Rule.invert.reader) z :=
  B.upper (x := 1) (y := 0) (by decide) (by decide) (by intros; linarith)

def deterministic : ℚ := min B.hi (1 - B.lo)

/-- Either keep all clean inputs correct, or bet on the presence of a fault. -/
theorem deterministic_iff (z : ℚ) :
    (∃ r : Reader Bool, B.Within (error r) z) ↔ B.deterministic ≤ z := by
  rw [deterministic, min_le_iff]
  constructor
  · rintro ⟨r, h⟩
    have clean0 := (error_nonneg r _).trans (clean_le _ false)
    have faulty0 := (error_nonneg r _).trans (late_le _ false)
    have faultCase (one : 1 ≤ faultRisk (error r)) : B.hi ≤ z := by
      have paid := h B.hi B.ordered le_rfl
      have a := mul_nonneg (sub_nonneg.mpr B.unit) clean0
      have b := mul_le_mul_of_nonneg_left one (B.nonneg.trans B.ordered)
      linarith
    obtain ⟨plan, sub⟩ := frontier r
    have hit (x) (hx : x ∈ plan.misses) : error r x = 1 := ite_eq_left (sub hx)
    cases plan with
    | concede b =>
      have he := hit (late b) (by simp [Rule.misses])
      exact .inl (faultCase (he.ge.trans (late_le _ b)))
    | commit c d =>
      have he := hit (splitPair false c) (by simp [Rule.misses])
      exact .inl (faultCase (he.ge.trans (split_le _ false c)))
    | invert =>
      have he := hit (clean false) (by simp [Rule.misses])
      have one := he.ge.trans (clean_le (error r) false)
      have paid := h B.lo le_rfl B.ordered
      have a := mul_nonneg B.nonneg faulty0
      have b := mul_le_mul_of_nonneg_left one (sub_nonneg.mpr (B.ordered.trans B.unit))
      right
      linarith
  · rintro (cheap | cheap)
    · exact ⟨(Rule.concede false).reader,
        B.upper (x := 0) (y := 1) (by decide) (by decide) (by intros; linarith)⟩
    · exact ⟨_, B.invert_bound cheap⟩

end Band

/-- Finite lotteries over whole one-bit programs. Each branch weight is
conditional on reaching the node. No observation can affect this choice. -/
inductive Lottery where
  | pure (r : Reader Bool)
  | mix (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) (left right : Lottery)

namespace Lottery

def risk : Lottery → Word → ℚ
  | .pure r, x => error r x
  | .mix p _ _ l r, x => p * l.risk x + (1 - p) * r.risk x

/-- Four programs with disjoint failure sets covering all six faulty words. -/
def four : Lottery :=
  .mix (1 / 2) (by norm_num) (by norm_num)
    (.mix (1 / 2) (by norm_num) (by norm_num)
      (.pure (Rule.concede false).reader) (.pure (Rule.concede true).reader))
    (.mix (1 / 2) (by norm_num) (by norm_num)
      (.pure (Rule.commit false false).reader) (.pure (Rule.commit true true).reader))

def five : Lottery := .mix (1 / 5) (by norm_num) (by norm_num) (.pure Rule.invert.reader) four

theorem four_risk : cleanRisk four.risk = 0 ∧ faultRisk four.risk = 1 / 4 := by
  norm_num [cleanRisk, faultRisk, four, risk, Rule.error_eq, Rule.misses, late, clean, splitPair]

theorem five_risk (x : Word) : five.risk x = 1 / 5 := by
  rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
    norm_num [five, four, risk, Rule.error_eq, Rule.misses, late, clean, splitPair]

/-- Each setting selects a deterministic program, which fails somewhere.
Its entire mass is charged to the risk on that input. -/
theorem five_needed {ι : Type} [Fintype ι] (r : ι → Reader Bool) (w : ι → ℚ)
    (pos : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (ok : ∀ x, ∑ i, w i * error (r i) x ≤ 1 / 5) : 5 ≤ Fintype.card ι := by
  have small (i : ι) : w i ≤ 1 / 5 := by
    obtain ⟨plan, sub⟩ := frontier (r i)
    obtain ⟨x, hx⟩ : plan.misses.Nonempty := by cases plan <;> simp [Rule.misses]
    have h := Finset.single_le_sum (f := fun j => w j * error (r j) x)
      (fun j _ => mul_nonneg (pos j) (error_nonneg _ _)) (Finset.mem_univ i)
    simpa [error, sub hx] using h.trans (ok x)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => small i)
  rw [total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have bound : (5 : ℚ) ≤ Fintype.card ι := by linarith
  exact_mod_cast bound

theorem nonneg (p : Lottery) (x : Word) : 0 ≤ p.risk x := by
  induction p with
  | pure r => exact error_nonneg r x
  | mix _ lo hi _ _ l r =>
    exact add_nonneg (mul_nonneg lo l) (mul_nonneg (sub_nonneg.mpr hi) r)

/-- These five words hit every deterministic failure set. -/
theorem witness (p : Lottery) :
    1 ≤ p.risk (clean false) + p.risk (late false) + p.risk (late true) +
      p.risk (splitPair false false) + p.risk (splitPair false true) := by
  induction p with
  | pure r =>
    simp only [risk]
    obtain ⟨plan, sub⟩ := frontier r
    have a := error_nonneg r (clean false)
    have b := error_nonneg r (late false)
    have c := error_nonneg r (late true)
    have d := error_nonneg r (splitPair false false)
    have e := error_nonneg r (splitPair false true)
    have hit (x) (hx : x ∈ plan.misses) : error r x = 1 := ite_eq_left (sub hx)
    cases plan with
    | invert =>
      have := hit (clean false) (by simp [Rule.misses])
      linarith
    | concede i =>
      have := hit (late i) (by simp [Rule.misses])
      cases i <;> linarith
    | commit i j =>
      have := hit (splitPair false i) (by simp [Rule.misses])
      cases i <;> linarith
  | mix p lo hi l r hl hr =>
    simp only [risk]
    linarith only [mul_le_mul_of_nonneg_left hl lo,
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hi)]

theorem tradeoff (p : Lottery) : 1 ≤ cleanRisk p.risk + 4 * faultRisk p.risk := by
  linarith only [p.witness, clean_le p.risk false, late_le p.risk false, late_le p.risk true,
    split_le p.risk false false, split_le p.risk false true]

end Lottery

namespace Band

variable (B : Band)

def lottery : ℚ := min (min (B.hi / 4) (1 - B.lo)) (1 / 5)

/-- A common lower bound for any implementation satisfying the linear tradeoff. -/
theorem lottery_lower {L : Word → ℚ} {z : ℚ} (h : B.Within L z) (pos : ∀ x, 0 ≤ L x)
    (trade : 1 ≤ cleanRisk L + 4 * faultRisk L) : B.lottery ≤ z := by
  rw [lottery, min_le_iff, min_le_iff]
  have x := (pos _).trans (clean_le _ false)
  have y := (pos _).trans (late_le _ false)
  by_cases low : B.hi ≤ 4 / 5
  · left; left
    have a := mul_nonneg (show 0 ≤ 4 - 5 * B.hi by linarith) x
    have b := mul_le_mul_of_nonneg_left trade (B.nonneg.trans B.ordered)
    linarith only [a, b, h B.hi B.ordered le_rfl]
  by_cases high : 4 / 5 ≤ B.lo
  · left; right
    have a := mul_nonneg (show 0 ≤ 5 * B.lo - 4 by linarith) y
    have b := mul_le_mul_of_nonneg_left trade (sub_nonneg.mpr (B.ordered.trans B.unit))
    linarith only [a, b, h B.lo le_rfl B.ordered]
  · right
    linarith only [trade, h (4 / 5) (by linarith) (by linarith)]

theorem lottery_iff (z : ℚ) :
    (∃ p : Lottery, B.Within p.risk z) ↔ B.lottery ≤ z := by
  constructor
  · rintro ⟨p, h⟩
    exact B.lottery_lower h p.nonneg p.tradeoff
  · rw [lottery, min_le_iff, min_le_iff]
    rintro ((h | h) | h)
    · exact ⟨Lottery.four, B.upper Lottery.four_risk.1.le Lottery.four_risk.2.le
        (by intros; linarith)⟩
    · exact ⟨.pure Rule.invert.reader, B.invert_bound h⟩
    · refine ⟨Lottery.five, ?_⟩
      apply B.upper (x := 1 / 5) (y := 1 / 5)
      · simp [cleanRisk, Lottery.five_risk]
      · simp [faultRisk, Lottery.five_risk]
      · intros; linarith

end Band

end Rati.Physics.Stream.Triple
