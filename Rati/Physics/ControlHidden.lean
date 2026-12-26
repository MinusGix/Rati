/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkCoordinates
public import Rati.Physics.ControlWritableFeedback
public import Rati.Physics.ControlFamilyCuts
public import Rati.Physics.ControlHistoryGroups

/-!
# Dependence hidden from a writable display

An edit updates any subset of display bits, or toggles one residual bit
if its guard is true. Changing *all* guards leaves the strongest guarantees,
the action on those guarantees, each word's full physical image, and even
the image of each display-based feedback plan unchanged.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Hidden

open Embedded
open HistoryGroups (paint)

variable {I J O : Type}

abbrev Bits (I : Type) := I → Bool
abbrev Input (I J : Type) := (I → Option Bool) ⊕ J
abbrev State (I J : Type) := Bits I × Bits J

def writeAll (v : Bits I) : Input I J := .inl fun i => some (v i)

def display (I J : Type) : EditAction (Bits I) (Input I J) where
  move v
    | .inl w => paint w v
    | .inr _ => v

variable [DecidableEq J]

def toggle (h : Bits J) (j : J) (b : Bool) : Bits J :=
  fun i => if i = j then h i ^^ b else h i

@[simp] theorem toggle_at (h : Bits J) (j : J) (b : Bool) : toggle h j b j = (h j ^^ b) :=
  ite_eq_left rfl

@[simp] theorem toggle_false (h : Bits J) (j : J) : toggle h j false = h := by
  funext i
  simp [toggle]

@[simp] theorem toggle_twice (h : Bits J) (j : J) (b : Bool) :
    toggle (toggle h j b) j b = h := by
  funext i
  by_cases eq : i = j <;> simp [toggle, eq]

theorem toggle_injective (h : Bits J) (j : J) : Function.Injective (toggle h j) := by
  intro a b eq
  have e := congrFun eq j
  rw [toggle_at, toggle_at] at e
  exact (by decide : ∀ x a b : Bool, (x ^^ a) = (x ^^ b) → a = b) _ _ _ e

variable (G : J → Bits I → Bool)

def device : EditAction (State I J) (Input I J) where
  move z
    | .inl w => (paint w z.1, z.2)
    | .inr j => (z.1, toggle z.2 j (G j z.1))

theorem read_step (z : State I J) (a : Input I J) :
    ((device G).move z a).1 = (display I J).move z.1 a := by
  cases a <;> rfl

@[simp] theorem set_display (z : State I J) (v : Bits I) :
    (device G).move z (writeAll v) = (v, z.2) := rfl

theorem writable : (device G).WritablePart Prod.fst := by
  constructor
  · exact fun v => ⟨[writeAll v], fun _ => rfl⟩
  · intro x a
    refine ⟨?_, ?_, ?_⟩
    · intro y e
      change ((device G).move y a).1 = ((device G).move x a).1
      rw [read_step, read_step, show y.1 = x.1 from e]
    · rintro ⟨v, h⟩ (hv : v = x.1) ⟨w, k⟩ (hw : w = x.1) eq
      subst v w
      refine Prod.ext rfl ?_
      change h = k
      cases a with
      | inl => exact congrArg Prod.snd eq
      | inr j =>
        have same := congrArg (fun z => toggle z.2 j (G j x.1)) eq
        simpa only [device, toggle_twice] using same
    · rintro ⟨v, h⟩ (hv : v = _)
      subst v
      cases a with
      | inl => exact ⟨(x.1, h), rfl, rfl⟩
      | inr j =>
        exact ⟨(x.1, toggle h j (G j x.1)), rfl, Prod.ext rfl (toggle_twice ..)⟩

theorem presents : (display I J).Presents (device G) Prod.fst :=
  ⟨read_step G, [], fun v => ⟨(v, fun _ => false), rfl⟩⟩

theorem minimal_iff (D : Set (State I J)) :
    (device G).MinimalImage D ↔ ∃ v, D = {x | x.1 = v} := by
  constructor
  · intro best
    obtain ⟨v, _, eq⟩ := (writable G).captures.fiber best
    exact ⟨v, eq⟩
  · rintro ⟨v, rfl⟩
    exact (writable G).minimal v

theorem word_image (w : List (Input I J)) :
    (device G).image w = Prod.fst ⁻¹' (display I J).image w := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, ((presents G).execute w x).symm⟩
  · rintro ⟨v, eq⟩
    let x : State I J := (v, fun _ => false)
    exact (writable G).saturated (x := (device G).execute w x) ⟨x, rfl⟩
      (eq.symm.trans ((presents G).execute w x).symm)

theorem same_image (F : J → Bits I → Bool) (w : List (Input I J)) :
    (device G).image w = (device F).image w := by rw [word_image, word_image]

/-- Allow arbitrary feedback based on the display, with arbitrary
initial restrictions on the display and unknown residual data. -/
theorem same_feedback (F : J → Bits I → Bool) (sense : Bits I → O)
    {n : ℕ} (p : Plan O (Input I J) n) (B : Set (Bits I)) :
    p.run ((device G).feedback (sense ∘ Prod.fst)) '' (Prod.fst ⁻¹' B) =
    p.run ((device F).feedback (sense ∘ Prod.fst)) '' (Prod.fst ⁻¹' B) := by
  rw [(writable G).feedback_image (read_step G), (writable F).feedback_image (read_step F)]

/-- Compare testing the guard before and after writing a reference
display. The visible output is fixed. Equality of the residuals is
exactly a test of the original guard value. -/
theorem probe_iff (j : J) (v : Bits I) (x : State I J) :
    (device G).execute [.inr j, writeAll v] x = (device G).execute [writeAll v, .inr j] x ↔
      G j x.1 = G j v := by
  change (v, toggle x.2 j (G j x.1)) = (v, toggle x.2 j (G j v)) ↔ _
  exact ⟨fun eq => toggle_injective _ _ (congrArg Prod.snd eq), fun eq => by rw [eq]⟩

end Rati.Physics.EditAction.Hidden
