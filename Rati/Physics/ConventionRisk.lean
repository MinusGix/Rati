/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.ConventionDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How much drift can a reader tolerate?

Choose one reader before the flip rate is known. A band here describes
convention drift. Every input word is still possible at every rate.
-/

@[expose] public section

namespace Rati.Physics.Stream.Triple.Drift

/-- Error as a function of the chance of guessing the write setting wrong. -/
def value (e : ℚ) := 1 / (4 - 2 * e)

variable {e d z : ℚ}

private theorem value_le (h : e ≤ 1 / 2) : value e ≤ z ↔ 1 ≤ z * (4 - 2 * e) :=
  div_le_iff₀ (by linarith)

private theorem value_pos (h : e ≤ 1 / 2) : 0 < value e :=
  div_pos (by decide) (by linarith)

theorem value_lt_third (h : e ≤ 1 / 2) : value e < 1 / 3 ↔ e < 1 / 2 := by
  rw [value, div_lt_iff₀ (by linarith : 0 < 4 - 2 * e)]
  constructor <;> intro <;> linarith

/-- On agreement save the agreed value. Otherwise save the complement
of the setting. When the bit conflicts with the last report, trust it
fully if it matches the setting, and with reduced probability otherwise. -/
def tuned (e : ℚ) (h : e ≤ 1 / 2) : Code where
  save i a b := if (if a = b then a else !i) then 1 else 0
  flip j c s := if s = c then 0 else if s = j then 1 else 1 - 2 * value e
  save_ok i a b := by cases i <;> cases a <;> cases b <;> simp
  flip_ok _ _ _ := by
    have a : value e ≤ 1 / 2 := (value_le h).mpr (by linarith)
    have b := value_pos h
    split
    · simp
    · split <;> constructor <;> linarith

theorem tuned_clean (h : e ≤ 1 / 2) (d : ℚ) (b : Bool) :
    (tuned e h).risk d (clean b) = 0 := by
  cases b <;> simp [Code.risk_clean, Code.total, Code.change, Code.read, blend, tuned]

theorem tuned_late (h : e ≤ 1 / 2) (d : ℚ) (b : Bool) :
    (tuned e h).risk d (late b) = value e := by
  cases b <;> simp [Code.risk_late, Code.total, Code.change, Code.read, blend, tuned] <;> ring

theorem tuned_split (h : e ≤ 1 / 2) (d : ℚ) (a c : Bool) :
    (tuned e h).risk d (splitPair a c) = (1 - (1 - d) * (2 * value e)) / 2 := by
  cases a <;> cases c <;>
    simp [Code.risk_split, Code.total, Code.change, Code.read, blend, tuned] <;> ring

/-- The worst late fault stays fixed. Disagreement gets cheaper when the
setting is more reliable than budgeted. -/
theorem tuned_upper (h : e ≤ 1 / 2) (hd : d ≤ e) (x : Word) :
    (tuned e h).risk d x ≤ value e := by
  rcases x with ⟨a, b, c⟩
  by_cases agree : a = b
  · subst b
    by_cases same : a = c
    · subst c
      exact (tuned_clean h d a).le.trans (value_pos h).le
    · have eq : c = !a := by cases a <;> cases c <;> simp_all
      subst c
      exact (tuned_late h d a).le
  · have eq : b = !a := by cases a <;> cases b <;> simp_all
    subst b
    change (tuned e h).risk d (splitPair a c) ≤ _
    rw [tuned_split]
    linarith only [(value_le h).mp le_rfl, mul_le_mul_of_nonneg_right hd (value_pos h).le]

/-- Reverse the interpretation of the read setting. -/
def Code.reverse (P : Code) : Code where
  save := P.save
  save_ok := P.save_ok
  flip j := P.flip (!j)
  flip_ok j := P.flip_ok (!j)

theorem Code.reverse_risk (P : Code) (d : ℚ) (x : Word) :
    P.reverse.risk d x = P.risk (1 - d) x := by
  have eq : P.reverse.read d = P.read (1 - d) := by
    funext i c s
    simp [read, reverse, blend, add_comm]
  unfold risk total change
  rw [eq]
  rfl

/-- The largest unavoidable chance of guessing the old setting incorrectly. -/
def radius (B : Band) := min (1 / 2) (min B.hi (1 - B.lo))

def Robust (B : Band) (P : Code) (z : ℚ) : Prop :=
  ∀ d, B.lo ≤ d → d ≤ B.hi → ∀ x, P.risk d x ≤ z

/-- With no reliable orientation, use the earlier fresh-coin rule. -/
def ignoreSetting : Code where
  save _ := Fresh.balanced.save
  save_ok _ := Fresh.balanced.save_ok
  flip _ c s := if s = c then 0 else 2 / 3
  flip_ok _ _ _ := by split <;> norm_num

theorem ignoreSetting_risk (d : ℚ) (x : Word) :
    ignoreSetting.risk d x = Fresh.balanced.risk x := by
  rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
    norm_num [Code.risk, Code.total, Code.change, Code.read, ignoreSetting, blend, truth,
      Fresh.balanced, Fresh.risk, Fresh.output, Fresh.mix] <;> ring

theorem robust_iff (B : Band) (z : ℚ) :
    (∃ P : Code, Robust B P z) ↔ value (radius B) ≤ z := by
  by_cases low : B.hi ≤ 1 / 2
  · have r : radius B = B.hi := by
      rw [radius, min_eq_left (show B.hi ≤ 1 - B.lo by linarith [B.ordered]), min_eq_right low]
    rw [r]
    constructor
    · rintro ⟨P, ok⟩
      exact (value_le low).mpr (Code.lower (B.nonneg.trans B.ordered) low (ok _ B.ordered le_rfl))
    · exact fun hz => ⟨tuned B.hi low, fun _ _ hd x => (tuned_upper low hd x).trans hz⟩
  by_cases high : 1 / 2 ≤ B.lo
  · have half : 1 - B.lo ≤ 1 / 2 := by linarith
    have r : radius B = 1 - B.lo := by
      rw [radius, min_eq_right (show 1 - B.lo ≤ B.hi by linarith), min_eq_right half]
    rw [r]
    constructor
    · rintro ⟨P, ok⟩
      apply (value_le half).mpr
      apply Code.lower (P := P.reverse) (by linarith [B.ordered, B.unit]) half
      intro x
      rw [Code.reverse_risk, sub_sub_cancel]
      exact ok _ le_rfl B.ordered x
    · intro hz
      refine ⟨(tuned (1 - B.lo) half).reverse, ?_⟩
      intro d hd _ x
      rw [Code.reverse_risk]
      exact (tuned_upper half (sub_le_sub_left hd 1) x).trans hz
  · have r : radius B = 1 / 2 := min_eq_left (le_min (by linarith) (by linarith))
    rw [r]
    constructor
    · rintro ⟨P, ok⟩
      exact (value_le le_rfl).mpr (Code.lower (by norm_num) le_rfl
        (ok (1 / 2) (by linarith) (by linarith)))
    · intro hz
      refine ⟨ignoreSetting, ?_⟩
      intro d _ _ x
      rw [ignoreSetting_risk]
      apply le_trans _ hz
      rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
        norm_num [Fresh.balanced, Fresh.risk, Fresh.output, Fresh.mix, truth, value]

theorem minimax_iff (l : 0 ≤ d) (h : d ≤ 1 / 2) (z : ℚ) :
    (∃ P : Code, ∀ x, P.risk d x ≤ z) ↔ value d ≤ z := by
  constructor
  · rintro ⟨P, ok⟩
    exact (value_le h).mpr (Code.lower l h ok)
  · exact fun hz => ⟨tuned d h, fun x => (tuned_upper h le_rfl x).trans hz⟩

/-- Probability that an odd number of independent flips occurred during
the wait. The stored bit itself stays intact. -/
def mismatch (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => blend p (mismatch p n) (1 - mismatch p n)

theorem bias (p : ℚ) (n : ℕ) : 1 - 2 * mismatch p n = (1 - 2 * p) ^ n := by
  induction n with
  | zero => simp [mismatch]
  | succ n ih =>
    rw [pow_succ, ← ih, mismatch, blend]
    ring

/-- Composing one more noisy read is equivalent to updating the mismatch
probability. This holds for every decoder and either register value. -/
theorem read_succ (P : Code) (p : ℚ) (n : ℕ) (i c s : Bool) :
    P.read (mismatch p (n + 1)) i c s =
      blend p (P.read (mismatch p n) i c s) (P.read (mismatch p n) (!i) c s) := by
  simp only [Code.read, mismatch, Bool.not_not, blend]
  ring

/-- A known finite delay never completely destroys the advantage when
each flip probability is below half. The program can depend on the delay. -/
theorem finite_wait {p : ℚ} (l : 0 ≤ p) (h : p < 1 / 2) (n : ℕ) :
    (∃ P : Code, ∀ x, P.risk (mismatch p n) x < 1 / 3) ∧
    ∀ z, (∃ P : Code, ∀ x, P.risk (mismatch p n) x ≤ z) ↔
      1 / (3 + (1 - 2 * p) ^ n) ≤ z := by
  have pos : 0 < (1 - 2 * p) ^ n := pow_pos (by linarith) _
  have small : (1 - 2 * p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have eq := bias p n
  have lo : 0 ≤ mismatch p n := by linarith
  have hi : mismatch p n < 1 / 2 := by linarith
  constructor
  · exact ⟨tuned _ hi.le, fun x =>
      (tuned_upper hi.le le_rfl x).trans_lt ((value_lt_third hi.le).mpr hi)⟩
  · intro z
    rw [minimax_iff lo hi.le, value, ← eq,
      show 4 - 2 * mismatch p n = 3 + (1 - 2 * mismatch p n) by ring]

end Rati.Physics.Stream.Triple.Drift
