/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameGreatest
import Rati.LogicalInduction.CompactGameFan

/-!
# Reports about a fair price

The known payoff is one half. All prices in the unit interval
except the fair price are permitted. Asking whether the price is
above one half is safe. Asking whether it is below one half is
also safe. The two questions together admit a funded exploiter.
-/

namespace LogicalConceptsExamples

open Rati.LogicalInduction

open Compact Compact.Game Compact.Game.Reports
open Compact.Game.Known

def fair (_ : Unit) : ℚ := 1 / 2

def rows (_ : ℕ) := {p : Unit → ℚ | 0 ≤ p () ∧ p () ≤ 1 ∧ p () ≠ 1 / 2}

def sign (up : Bool) (q : ℚ) := if up then 1 / 2 < q else q < 1 / 2

def question (up : Bool) : Reports Unit Unit Prop where
  ask _ p := sign up (p ())
  read _ := (Reads.get ()).map (sign up)

def both := (question true).combine (question false)

#guard [0, 1/2, 1].map (fun x : ℚ => (decide (1/2 < x), decide (x < 1/2))) ==
  [(false, true), (false, false), (true, false)]

theorem alone (up : Bool) : (question up).Joint worlds (pay fair) rows := by
  apply known_iff.mpr
  refine ⟨fun _ => ⟨0, by norm_num [rows]⟩, Filter.Eventually.of_forall fun _ =>
    neighborhood.mpr fun J F ε pos => ?_⟩
  let d := min ε (1/4)
  have dp : 0 < d := lt_min pos (by norm_num)
  have le : d ≤ 1/4 := min_le_right ..
  have close : d ≤ ε := min_le_left ..
  cases up
  · refine ⟨fun _ => 1/2 + d, ⟨?_, fun _ _ => ?_⟩, fun _ _ => ?_⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · simp [question, sign, fair, dp.le]
    simp [fair, abs_of_pos dp, close]
  refine ⟨fun _ => 1/2 - d, ⟨?_, fun _ _ => ?_⟩, fun _ _ => ?_⟩
  · exact ⟨by linarith, by linarith, by linarith⟩
  · simp [question, sign, fair, dp.le]
  simp [fair, abs_of_pos dp, close]

theorem together : ¬ both.Joint worlds (pay fair) rows := by
  intro ok
  obtain ⟨n, h⟩ := (known_iff.mp ok).2.exists
  obtain ⟨p, ⟨⟨_, _, ne⟩, yes⟩, _⟩ :=
    neighborhood.mp h {Sum.inl (), Sum.inr ()} ∅ 1 one_pos
  have above : sign true (p ()) = sign true (fair ()) :=
    Sum.inl.inj (yes (.inl ()) (by simp))
  have below : sign false (p ()) = sign false (fair ()) :=
    Sum.inr.inj (yes (.inr ()) (by simp))
  simp only [sign, fair, Bool.false_eq_true, ite_false, ite_true,
    lt_self_iff_false, eq_iff_iff, iff_false, not_lt] at above below
  exact ne (le_antisymm above below)

example : ∃ z, Legal both.view z ∧ Funded worlds (pay fair) z ∧
    Defeats worlds (pay fair) rows z :=
  Reports.attack (fun h => together (Reports.joint h))

example {I X : Type*} (R : Reports Unit I X) : ¬ R.Greatest worlds (pay fair) rows := by
  intro h
  have knows := combine_iff.mpr ⟨h.determines (alone true), h.determines (alone false)⟩
  exact together (knows.joint h.1)

example (D : ℕ → Set (Unit → ℚ)) :
    ∃ K : Set Fan.Questions, K.Countable ∧ ∀ L ⊇ K,
      (Fan.questions.restrict L).rows D = Fan.questions.rows D :=
  Fan.questions.thin D

example {I X : Type*} [Countable I] (B : Reports Unit I X) :
    ¬ (Fan.questions.Determines B ∧ B.Determines Fan.questions) :=
  Fan.no_basis B

end LogicalConceptsExamples
