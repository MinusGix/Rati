/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.ConventionRisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seeing a convention change and choosing the physical labels

A perfect alarm tells the decoder whether the setting changed. Separately,
compare two encodings that agree on every word at zero drift.
-/

@[expose] public section

namespace Rati.Physics.Stream.Triple.Drift

/-- Only the last tick sees the alarm. Both branches share the same writer. -/
structure Alarm where
  normal : Code
  afterFlip : Bool → Bool → Bool → ℚ
  after_ok : ∀ j c s, 0 ≤ afterFlip j c s ∧ afterFlip j c s ≤ 1

namespace Alarm

variable (A : Alarm)

/-- Conditional mismatch branch. The reader sees the opposite setting. -/
def changed : Code := { A.normal with flip := A.afterFlip, flip_ok := A.after_ok }

def risk (d : ℚ) (x : Word) :=
  blend d (A.normal.risk 0 x) (A.changed.risk 1 x)

/-- With a stable setting, the decoder can simulate the drift and alarm
using its own private randomness. -/
def simulate (d : ℚ) (l : 0 ≤ d) (h : d ≤ 1) : Code where
  save := A.normal.save
  save_ok := A.normal.save_ok
  flip i c s := blend d (A.normal.flip i c s) (A.afterFlip (!i) c s)
  flip_ok i c s := by
    have a := A.normal.flip_ok i c s
    have b := A.after_ok (!i) c s
    have p := sub_nonneg.mpr h
    unfold blend
    exact ⟨add_nonneg (mul_nonneg p a.1) (mul_nonneg l b.1),
      by linarith only [mul_le_mul_of_nonneg_left a.2 p, mul_le_mul_of_nonneg_left b.2 l]⟩

theorem simulate_risk (d : ℚ) (l : 0 ≤ d) (h : d ≤ 1) (x : Word) :
    (A.simulate d l h).risk 0 x = A.risk d x := by
  simp only [risk, Code.risk, Code.total, Code.change, Code.read, simulate, changed, blend]
  split <;> ring

/-- Knowing the flip lets us recover the write setting exactly. -/
def correct (P : Code) : Alarm where
  normal := P
  afterFlip j := P.flip (!j)
  after_ok j := P.flip_ok (!j)

theorem correct_risk (P : Code) (d : ℚ) (x : Word) :
    (correct P).risk d x = P.risk 0 x := by
  change blend d (P.risk 0 x) (P.reverse.risk 1 x) = _
  rw [Code.reverse_risk, sub_self]
  unfold blend
  ring

/-- A single corrected program works across the entire interval. -/
theorem robust_iff (B : Band) (z : ℚ) :
    (∃ A : Alarm, ∀ d, B.lo ≤ d → d ≤ B.hi → ∀ x, A.risk d x ≤ z) ↔ 1 / 4 ≤ z := by
  constructor
  · rintro ⟨D, ok⟩
    have h := B.ordered.trans B.unit
    have bound := Code.lower (P := D.simulate B.lo B.nonneg h) (d := 0) (z := z)
      le_rfl (by norm_num) (fun x => by rw [simulate_risk]; exact ok _ le_rfl B.ordered x)
    linarith
  · intro hz
    have h : (0 : ℚ) ≤ 1 / 2 := by norm_num
    refine ⟨correct (tuned 0 h), ?_⟩
    intro d _ _ x
    rw [correct_risk]
    exact (tuned_upper h le_rfl x).trans (by simpa [value] using hz)

end Alarm

/-- The old favorite-value program, with the original register labels. -/
def original : Code where
  save i := (Modes.favor i).save
  save_ok i := (Modes.favor i).save_ok
  flip j c s :=
    let p := (Modes.favor j).reply s c
    if c then 1 - p else p
  flip_ok j c s := by
    have p := (Modes.favor j).reply_ok s c
    dsimp only
    split <;> constructor <;> linarith

/-- With the settings matched, complementing the register in the zero
setting preserves even the response conditioned on each write setting. -/
theorem same_when_stable (i c a b : Bool) :
    original.change 0 i c a b = (tuned 0 (by norm_num)).change 0 i c a b := by
  cases i <;> cases c <;> cases a <;> cases b <;>
    norm_num [Code.change, Code.read, blend, original, Modes.favor, tuned, value]

theorem original_clean (d : ℚ) (b : Bool) :
    original.risk d (clean b) = 3 * d / 4 := by
  cases b <;>
    norm_num [Code.risk_clean, Code.total, Code.change, Code.read, blend, original,
      Modes.favor] <;> ring

theorem original_late (d : ℚ) (b : Bool) :
    original.risk d (late b) = (1 + 3 * d) / 4 := by
  cases b <;>
    norm_num [Code.risk_late, Code.total, Code.change, Code.read, blend, original,
      Modes.favor] <;> ring

theorem original_split (d : ℚ) (a c : Bool) :
    original.risk d (splitPair a c) = 1 / 4 := by
  cases a <;> cases c <;>
    norm_num [Code.risk_split, Code.total, Code.change, Code.read, blend, original,
      Modes.favor] <;> ring

private theorem all_words {L : Word → ℚ} {z : ℚ}
    (x : ∀ b, L (clean b) ≤ z) (y : ∀ b, L (late b) ≤ z)
    (w : ∀ a c, L (splitPair a c) ≤ z) : ∀ u, L u ≤ z := by
  rintro ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
    first | exact x false | exact x true | exact y false | exact y true |
      exact w false false | exact w false true | exact w true false | exact w true true

theorem original_iff {d : ℚ} (l : 0 ≤ d) (z : ℚ) :
    (∀ x, original.risk d x ≤ z) ↔ (1 + 3 * d) / 4 ≤ z := by
  constructor
  · intro h
    exact (original_late d false).symm.le.trans (h _)
  · intro h
    apply all_words
    · intro b; rw [original_clean]; linarith
    · intro b; rw [original_late]; exact h
    · intro a c; rw [original_split]; linarith

theorem relabeled_iff {d : ℚ} (l : 0 ≤ d) (z : ℚ) :
    (∀ x, (tuned 0 (by norm_num)).risk d x ≤ z) ↔ (1 + d) / 4 ≤ z := by
  constructor
  · intro h
    have u := h (splitPair false false)
    rw [tuned_split, value] at u
    linarith
  · intro h
    apply all_words
    · intro b; rw [tuned_clean]; linarith
    · intro b; rw [tuned_late, value]; linarith
    · intro a c; rw [tuned_split, value]; linarith

end Rati.Physics.Stream.Triple.Drift
