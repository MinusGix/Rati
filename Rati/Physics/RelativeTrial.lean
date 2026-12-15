/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.RelativeIdentification

/-!
# Calibration from one uninterrupted trial

Replay archive x, apply the same action twice, and observe y then z.
No measurement of the initial state in sensor coordinates is available.
-/

@[expose] public section

namespace Rati.Physics.Relative

variable {A L S : Type}

/-- A changed reading rules out one entry, and that is the only constraint
on translations from this single trial when the dynamics are unknown. -/
theorem trial_iff (x y z : L) (a : A) (p : Equiv.Perm L) :
    (∃ W : World A L L, W.translate = p ∧ W.data.first x a = y ∧
      W.data.second x a a = z) ↔ (p y = x → y = z) := by
  classical
  constructor
  · rintro ⟨W, rfl, first, second⟩ eq
    have h := congrFun (W.fits x a) a
    rwa [first, eq, first, second] at h
  · intro h
    let f : L → A → L := fun w _ => if w = x then y else z
    let W := World.realize f p
    have one : W.data.first x a = y := by simp [W, f]
    refine ⟨W, World.realize_translate _ _, one, ?_⟩
    rw [← W.fits x a, one]
    simp only [W, World.realize_first, World.realize_translate, f]
    split
    · exact h (by assumption)
    · rfl

namespace World

variable (W : World A Bool S)

/-- For binary labels one changed pair fixes the entire dictionary.
The last reading names the initial state, and the action toggles both
sensor states. -/
theorem binary_trial (x : Bool) (a : A) (diff : W.data.first x a ≠ W.data.second x a a) :
    ∀ y, W.translate y = (y ^^ W.data.second x a a ^^ x) ∧ W.live y a = !y := by
  let b := W.data.first x a
  let c := W.data.second x a a
  have bc : b ≠ c := diff
  have move : W.live b a = c := (congrFun (W.second_eq x a) a).symm
  have ne : W.translate b ≠ x := by
    intro eq
    have h := congrFun (W.fits x a) a
    rw [show W.data.first x a = b from rfl, eq] at h
    exact diff h
  have other : W.translate b ≠ W.translate c := W.translate.injective.ne bc
  have back : W.translate c = x := by
    cases hb : W.translate b <;> simp [hb] at ne other <;> exact other.trans ne.symm
  have backMove : W.live c a = b := by rw [← W.translated c, back]
  intro y
  change W.translate y = (y ^^ c ^^ x) ∧ _
  have cases' : y = b ∨ y = c := by
    revert bc
    cases b <;> cases c <;> cases y <;> decide
  rcases cases' with rfl | rfl
  · rw [move]
    generalize W.translate b = k at ne ⊢
    revert bc ne
    cases b <;> cases c <;> cases k <;> cases x <;> decide
  · rw [back, backMove]
    revert bc
    cases b <;> cases c <;> cases x <;> decide

/-- With both starting labels available, some action must preserve a
distinction. It may be the identity or the toggle. -/
theorem binary_iff : W.Identified ↔ ∃ a, W.data.first false a ≠ W.data.first true a := by
  rw [identified_iff]
  constructor
  · rintro ⟨sep, _⟩
    by_contra! eq
    exact Bool.false_ne_true (sep (funext eq))
  · rintro ⟨a, diff⟩
    constructor
    · intro x y eq
      cases x <;> cases y
      · rfl
      · exact (diff (congrFun eq a)).elim
      · exact (diff (congrFun eq.symm a)).elim
      · rfl
    · intro y _ hy _
      have seen (v : Bool) : W.data.Seen v := by
        have alt : W.data.first false a = v ∨ W.data.first true a = v := by
          generalize W.data.first false a = b at diff ⊢
          generalize W.data.first true a = c at diff ⊢
          revert diff
          cases b <;> cases c <;> cases v <;> decide
        exact alt.elim (fun h => ⟨false, a, h⟩) (fun h => ⟨true, a, h⟩)
      exact (hy (seen y)).elim

end World

end Rati.Physics.Relative
