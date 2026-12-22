/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.SmallChanges

/-!
# Should somebody be paid for what they would gladly give?

A holder values keeping a thing at `e`, and another values having it at `v`. A pricing rule
`p e v` says what is paid when it changes hands. If a price depends on wants, both sides have a
reason to want otherwise, or to say so: the holder to be more attached, the other to care less.

`temptations_add_up`: judged by the wants they started with, the most the two can gain in this way
adds up to the whole gain from the trade, whatever the rule. So what a glad giver is not paid is
exactly what that giver could gain by becoming less glad. An equal split makes the larger of the two
temptations as small as it can be (`half_is_least`).
-/

namespace Rati.Bargaining.Gladness

/-- A pricing rule. The holder is never paid less than `floor e`, and the other never pays more than
the thing is worth to them. The trade takes place whenever `floor e ≤ v`. With `floor e = e` a holder
who wants to be rid of the thing may have to pay for that. With `floor e = max e 0` they never do. -/
structure Pricing (floor : ℝ → ℝ) where
  price : ℝ → ℝ → ℝ
  floor_le : ∀ e v, floor e ≤ v → floor e ≤ price e v
  le_value : ∀ e v, floor e ≤ v → price e v ≤ v

variable {floor : ℝ → ℝ} (P : Pricing floor)

/-- What the holder can gain by changing how much they want to keep the thing, if the trade still
takes place. The change is judged by the first wants, so only the price matters. -/
def holderGains (e v : ℝ) : Set ℝ := {g | ∃ e', floor e' ≤ v ∧ g = P.price e' v - P.price e v}

/-- What the other can gain by changing how much they want the thing. -/
def otherGains (e v : ℝ) : Set ℝ := {g | ∃ v', floor e ≤ v' ∧ g = P.price e v - P.price e v'}

/-- **The temptations add up to the whole gain.** Whatever the rule, the holder can gain exactly
what the price leaves to the other, and the other exactly what it leaves to the holder. -/
theorem temptations_add_up {e v : ℝ} (hv : floor v = v) (h : floor e ≤ v) :
    IsGreatest (holderGains P e v) (v - P.price e v) ∧
      IsGreatest (otherGains P e v) (P.price e v - floor e) ∧
      (v - P.price e v) + (P.price e v - floor e) = v - floor e := by
  refine ⟨⟨⟨v, hv.le, ?_⟩, ?_⟩, ⟨⟨floor e, le_rfl, ?_⟩, ?_⟩, by ring⟩
  · rw [le_antisymm (P.le_value v v hv.le) (hv.symm.le.trans (P.floor_le v v hv.le))]
  · rintro g ⟨e', he', rfl⟩
    linarith [P.le_value e' v he']
  · rw [le_antisymm (P.le_value e _ le_rfl) (P.floor_le e _ le_rfl)]
  · rintro g ⟨v', hv', rfl⟩
    linarith [P.floor_le e v' hv']

/-- **An equal split tempts least.** Under every rule one side can gain at least half of the gain
from the trade, and only the equal split keeps both to that. -/
theorem half_is_least (e v : ℝ) :
    (v - floor e) / 2 ≤ max (v - P.price e v) (P.price e v - floor e) ∧
      (max (v - P.price e v) (P.price e v - floor e) = (v - floor e) / 2 ↔
        P.price e v = (floor e + v) / 2) := by
  have h1 := le_max_left (v - P.price e v) (P.price e v - floor e)
  have h2 := le_max_right (v - P.price e v) (P.price e v - floor e)
  refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
  · rw [h] at h1 h2
    linarith
  · rw [h, max_eq_left] <;> linarith

/-- Such rules exist for every fixed share `s`. With `floor e = max e 0` this is `fromStart`. -/
def share {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Pricing floor where
  price e v := floor e + s * (v - floor e)
  floor_le e v h := le_add_of_nonneg_right (mul_nonneg h0 (sub_nonneg.mpr h))
  le_value e v _ := by nlinarith

theorem share_eq_fromStart {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {e : ℝ} (he : max e 0 ≤ 2) :
    (share (floor := fun e => max e 0) h0 h1).price e 2 = Worlds.fromStart s e 0 := by
  simp only [share, Worlds.fromStart, sub_zero, max_eq_right (sub_nonneg.mpr he)]

end Rati.Bargaining.Gladness
