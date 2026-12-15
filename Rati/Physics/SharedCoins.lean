/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.FreshCoins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How much random information must persist?

One register bit is passed forward. An independent mode can also control
both ticks. Even with additional fresh coins, two modes cannot attain
the unrestricted optimum of 1 / 5 on every input. Three modes suffice.
-/

@[expose] public section

namespace Rati.Physics.Stream.Triple

namespace Fresh

/-- Expected loss multiplied by five under one fixed test law. Split the
clean mass equally between 000 and 111. Put 1 / 5 on each of 001, 110, 010, 011. -/
def test (L : Word → ℚ) : ℚ :=
  (L (clean false) + L (clean true)) / 2 + L (late false) + L (late true) +
    L (splitPair false false) + L (splitPair false true)

/-- The three response pairs after 00, 01, 11 lie on one line segment.
Expanding the zero determinant relates their six errors. -/
private theorem identity (R : Fresh) :
    let x := R.risk (clean false)
    let t := R.risk (clean true)
    let y := R.risk (late false)
    let z := R.risk (late true)
    let u := R.risk (splitPair false false)
    let v := R.risk (splitPair false true)
    x * t + y + z + u + v = 1 + z * v + z * y + x * v + u * t + u * y := by
  simp [risk, truth, clean, late, splitPair, output, mix]
  ring

private theorem slack (R : Fresh) :
    1 + R.risk (late true) * R.risk (late false) +
      (R.risk (clean false) * (1 - R.risk (clean true)) +
       R.risk (clean true) * (1 - R.risk (clean false))) / 2 ≤ test R.risk := by
  unfold test
  have nz := R.nonneg (late true)
  have nv := R.nonneg (splitPair false true)
  have nu := R.nonneg (splitPair false false)
  have eq := identity R
  dsimp only at eq
  linarith only [eq, mul_nonneg nz nv, mul_nonneg (R.nonneg (clean false)) nv,
    mul_nonneg nu (R.nonneg (clean true)), mul_nonneg nu (R.nonneg (late false))]

theorem test_lower (R : Fresh) : 1 ≤ test R.risk := by
  have a : R.risk (clean false) ≤ 1 := (R.output_ok false false false).2
  have b : R.risk (clean true) ≤ 1 :=
    sub_le_self 1 (R.output_ok true true true).1
  linarith only [slack R, mul_nonneg (R.nonneg (late true)) (R.nonneg (late false)),
    mul_nonneg (R.nonneg (clean false)) (sub_nonneg.mpr b),
    mul_nonneg (R.nonneg (clean true)) (sub_nonneg.mpr a)]

/-- At equality, a single mode can put positive error on at most one
of the three words 000, 001, 110. -/
private theorem sparse (R : Fresh) (h : test R.risk ≤ 1) :
    (R.risk (clean false) = 0 ∧ R.risk (late false) = 0) ∨
    (R.risk (clean false) = 0 ∧ R.risk (late true) = 0) ∨
    (R.risk (late false) = 0 ∧ R.risk (late true) = 0) := by
  have a : R.risk (clean false) ≤ 1 := (R.output_ok false false false).2
  have b : R.risk (clean true) ≤ 1 :=
    sub_le_self 1 (R.output_ok true true true).1
  have xy := mul_nonneg (R.nonneg (clean false)) (sub_nonneg.mpr b)
  have yx := mul_nonneg (R.nonneg (clean true)) (sub_nonneg.mpr a)
  have yz := mul_nonneg (R.nonneg (late true)) (R.nonneg (late false))
  have s := slack R
  have zero : R.risk (late true) * R.risk (late false) = 0 := by linarith
  have either : R.risk (clean false) * (1 - R.risk (clean true)) = 0 := by linarith
  rcases mul_eq_zero.mp either with x | t
  · rcases mul_eq_zero.mp zero with z | y
    · exact .inr (.inl ⟨x, z⟩)
    · exact .inl ⟨x, y⟩
  · have other : R.risk (clean true) * (1 - R.risk (clean false)) = 0 := by linarith
    have one : R.risk (clean false) = 1 := by
      rcases mul_eq_zero.mp other with u | u <;> linarith
    unfold test at h
    have := R.nonneg (splitPair false false)
    have := R.nonneg (splitPair false true)
    have := R.nonneg (late false)
    have := R.nonneg (late true)
    right; right
    constructor <;> linarith

end Fresh

/-- A persistent program selector with optional fresh coins inside each mode. -/
inductive Modes where
  | single (R : Fresh)
  | choose (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) (left right : Modes)

namespace Modes

def risk : Modes → Word → ℚ
  | .single R, x => R.risk x
  | .choose p _ _ A B, x => p * A.risk x + (1 - p) * B.risk x

theorem lower (P : Modes) : 1 ≤ Fresh.test P.risk := by
  induction P with
  | single R => exact R.test_lower
  | choose p lo hi A B a b =>
    unfold Fresh.test at *
    simp only [risk]
    linarith only [mul_le_mul_of_nonneg_left a lo,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hi)]

theorem minimax (P : Modes) {z : ℚ} (ok : ∀ x, P.risk x ≤ z) : 1 / 5 ≤ z := by
  have h := P.lower
  unfold Fresh.test at h
  linarith only [h, ok (clean false), ok (clean true), ok (late false), ok (late true),
    ok (splitPair false false), ok (splitPair false true)]

private theorem tight (P : Modes) (ok : ∀ x, P.risk x ≤ 1 / 5) :
    Fresh.test P.risk = 1 ∧ P.risk (clean false) = 1 / 5 ∧
      P.risk (late false) = 1 / 5 ∧ P.risk (late true) = 1 / 5 := by
  have h := P.lower
  unfold Fresh.test at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [h, ok (clean false), ok (clean true), ok (late false), ok (late true),
      ok (splitPair false false), ok (splitPair false true)]

/-- A persistent Boolean selector, even arbitrarily biased, is insufficient. -/
theorem two_insufficient (A B : Fresh) (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    ¬ ∀ x, (choose p lo hi (.single A) (.single B)).risk x ≤ 1 / 5 := by
  intro ok
  obtain ⟨cost, x, y, z⟩ := tight _ ok
  have eq : p * Fresh.test A.risk + (1 - p) * Fresh.test B.risk = 1 := by
    unfold Fresh.test at *
    simp only [risk] at cost
    linarith only [cost]
  have a : p = 0 ∨ Fresh.test A.risk ≤ 1 := by
    by_contra! bad
    have pos := mul_pos (lt_of_le_of_ne lo bad.1.symm) (sub_pos.mpr bad.2)
    linarith only [pos, eq, mul_le_mul_of_nonneg_left B.test_lower (sub_nonneg.mpr hi)]
  have b : 1 - p = 0 ∨ Fresh.test B.risk ≤ 1 := by
    by_contra! bad
    have pos := mul_pos (lt_of_le_of_ne (sub_nonneg.mpr hi) bad.1.symm) (sub_pos.mpr bad.2)
    linarith only [pos, eq, mul_le_mul_of_nonneg_left A.test_lower lo]
  have few (R : Fresh) (w : ℚ) (h : w = 0 ∨ Fresh.test R.risk ≤ 1) :
      (w * R.risk (clean false) = 0 ∧ w * R.risk (late false) = 0) ∨
      (w * R.risk (clean false) = 0 ∧ w * R.risk (late true) = 0) ∨
      (w * R.risk (late false) = 0 ∧ w * R.risk (late true) = 0) := by
    rcases h with rfl | h
    · simp
    rcases R.sparse h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  simp only [risk] at x y z
  rcases few A p a with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
    rcases few B (1 - p) b with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;>
    linarith only [x, y, z, a₁, a₂, b₁, b₂]

/-- Remember whether both reports equal b. If so, say b. Otherwise
use b only when the final report is b and a fresh fair coin permits it. -/
def favor (b : Bool) : Fresh where
  save a a' := if a = b ∧ a' = b then 1 else 0
  reply s c := if s then (if b then 1 else 0)
    else if c = b then 1 / 2 else (if b then 0 else 1)
  save_ok a a' := by split <;> simp
  reply_ok s c := by cases s <;> cases c <;> cases b <;> norm_num

def two : Modes :=
  .choose (1 / 2) (by norm_num) (by norm_num) (.single (favor false)) (.single (favor true))

theorem two_risk : cleanRisk two.risk = 0 ∧ faultRisk two.risk = 1 / 4 := by
  norm_num [cleanRisk, faultRisk, two, risk, favor, Fresh.risk, Fresh.output, Fresh.mix,
    truth, clean, late, splitPair]

def three : Modes :=
  .choose (1 / 5) (by norm_num) (by norm_num) (.single (Fresh.deterministic .invert)) two

theorem three_risk (x : Word) : three.risk x = 1 / 5 := by
  rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
    norm_num [three, two, risk, favor, Fresh.deterministic, Fresh.risk, Fresh.output, Fresh.mix,
      truth, Rule.finish, Rule.save]

theorem nonneg (P : Modes) (x : Word) : 0 ≤ P.risk x := by
  induction P with
  | single R => exact R.nonneg x
  | choose _ lo hi _ _ l r =>
    exact add_nonneg (mul_nonneg lo l) (mul_nonneg (sub_nonneg.mpr hi) r)

theorem tradeoff (P : Modes) : 1 ≤ cleanRisk P.risk + 4 * faultRisk P.risk := by
  have h := P.lower
  unfold Fresh.test at h
  linarith only [h, clean_le P.risk false, clean_le P.risk true, late_le P.risk false,
    late_le P.risk true, split_le P.risk false false, split_le P.risk false true]

end Modes

/-- Fresh coins can reduce the number of persistent settings needed to implement
an optimal lottery. The best achievable risk on every band stays the same. -/
theorem Band.modes_iff (B : Band) (z : ℚ) :
    (∃ P : Modes, B.Within P.risk z) ↔ B.lottery ≤ z := by
  constructor
  · rintro ⟨P, h⟩
    exact B.lottery_lower h P.nonneg P.tradeoff
  · rw [Band.lottery, min_le_iff, min_le_iff]
    rintro ((h | h) | h)
    · exact ⟨Modes.two, B.upper Modes.two_risk.1.le Modes.two_risk.2.le (by intros; linarith)⟩
    · refine ⟨.single (Fresh.deterministic .invert), ?_⟩
      rw [show (Modes.single (Fresh.deterministic .invert)).risk = error Rule.invert.reader from
        funext (Fresh.deterministic_risk .invert)]
      exact B.invert_bound h
    · refine ⟨Modes.three, ?_⟩
      apply B.upper (x := 1 / 5) (y := 1 / 5)
      · simp [cleanRisk, Modes.three_risk]
      · simp [faultRisk, Modes.three_risk]
      · intros; linarith

end Rati.Physics.Stream.Triple
