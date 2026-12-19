/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlResets
public import Mathlib.Data.Fintype.Prod

/-!
# Reachability between known states does not suffice

A blind controller can apply any translation of two bits in one tick.
It can wait, but cannot force a common state from unknown starts. Copying
the first coordinate in the usual basis and copying it while preserving
parity are incompatible decompositions. In fact the center is trivial.
-/

@[expose] public section

namespace Rati.Physics.Embedded

namespace Translations

abbrev Bits := Bool × Bool

def add (s a : Bits) : Bits := (s.1 ^^ a.1, s.2 ^^ a.2)

def plant : Plant Bits Unit Bits := ⟨fun _ => (), add⟩

/-- Every known start can be sent to every target. -/
theorem transitive : ∀ s t, ∃ a, plant.advance s a = t := by decide

theorem wait : plant.Implements 1 id :=
  ⟨Plan.finish (false, false) [], funext (by decide : ∀ x, add x (false, false) = x)⟩

private theorem move {n : ℕ} (p : Plan Unit Bits n) : ∃ a, p.run plant = fun s => add s a := by
  induction p with
  | done =>
    exact ⟨(false, false), funext fun s =>
      ((show ∀ x, add x (false, false) = x by decide) s).symm⟩
  | step send next ih =>
    obtain ⟨a, ha⟩ := ih ()
    have assoc : ∀ x y z, add (add x y) z = add x (add y z) := by decide
    refine ⟨add (send ()) a, funext fun s => ?_⟩
    change (next ()).run plant (add s (send ())) = _
    rw [ha]
    exact assoc _ _ _

theorem no_reset : ¬ plant.Resettable := by
  intro h
  obtain ⟨_, p, eq⟩ := h (false, false)
  obtain ⟨a, ha⟩ := move p
  have diff : ∀ b, add (false, false) b ≠ add (true, true) b := by decide
  rw [ha] at eq
  exact diff a ((congrFun eq _).trans (congrFun eq _).symm)

private theorem act {n : ℕ} (a : Bits) : plant.Implements (n + 1) (fun s => add s a) :=
  show plant.Implements (n + 1) ((fun s => add s a) ∘ id) from
    (Plant.wait_for wait n).seq ⟨Plan.finish a [], rfl⟩

/-- Every rectangular operation respecting addition gives a decomposition. -/
def basis (pick : Bits → Bits → Bits)
    (diag : ∀ x, pick x x = x) (rect : ∀ x y z w, pick (pick x y) (pick z w) = pick x w)
    (law : ∀ x y a b, add (pick x y) (pick a b) = pick (add x a) (add y b)) :
    plant.Decomposition where
  pick
  diag
  rect
  preserve := by
    rintro _ _ ⟨p, rfl⟩ x y
    obtain ⟨a, eq⟩ := move p
    rw [eq]
    simpa only [diag] using law x y a a
  merge := by
    rintro (_ | n) _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    · cases p
      cases q
      exact ⟨.done, funext fun x => (diag x).symm⟩
    · obtain ⟨a, h⟩ := move p
      obtain ⟨b, k⟩ := move q
      rw [h, k]
      have eq : (fun s => pick (add s a) (add s b)) = fun s => add s (pick a b) :=
        funext fun s => by simpa only [diag] using (law s s a b).symm
      rw [eq]
      exact act _

/-- Keep the second bit of the second state. -/
def ordinary := basis (fun x y => (x.1, y.2)) (by decide) (by decide) (by decide)

/-- Keep the parity of the second state. -/
def parity := basis (fun x y => (x.1, x.1 ^^ y.1 ^^ y.2)) (by decide) (by decide) (by decide)

theorem incompatible : ¬ ordinary.Compatible parity := by
  intro h
  have e := h (false, false) (false, false) (true, false) (false, false)
  exact (by decide : true ≠ false) (congrArg Prod.snd e)

theorem no_common : ¬ plant.CommonCoordinates :=
  fun h => incompatible (h.compatible ordinary parity)

/-- The only rectangular operations on a two-element set are the two projections. -/
private theorem projections (f : Bool → Bool → Bool) (diag : ∀ x, f x x = x)
    (l : ∀ x y z, f (f x y) z = f x z) (r : ∀ x y z, f x (f y z) = f x z) :
    (∀ x y, f x y = x) ∨ (∀ x y, f x y = y) := by
  cases h : f false true
  · have e := r true false true
    rw [h, diag] at e
    left
    rintro (_ | _) (_ | _) <;> simp [h, diag, e]
  · have e := l false true false
    rw [h, diag] at e
    right
    rintro (_ | _) (_ | _) <;> simp [h, diag, e]

/-- Interchange with both bases forces the same projection on both bits. -/
theorem trivial_center (d : plant.Center) : d = ⊤ ∨ d = ⊥ := by
  let op := d.split.pick
  let f (x y : Bool) := (op (x, false) (y, false)).1
  have fst (x y : Bits) : (op x y).1 = f x.1 y.1 :=
    (congrArg Prod.fst (d.central ordinary x (false, false) y (false, false))).symm
  have bits (x y : Bits) : op x y = (f x.1 y.1, f x.2 y.2) := by
    have diag := d.central parity (x.2, false) (false, false) (y.2, false) (false, false)
    rw [d.split.diag] at diag
    have both := d.central ordinary x (x.2, x.2) y (y.2, y.2)
    change op x y = ((op x y).1, (op (x.2, x.2) (y.2, y.2)).2) at both
    simp only [parity, basis, Bool.xor_false] at diag
    change op (x.2, x.2) (y.2, y.2) = (f x.2 y.2, f x.2 y.2) at diag
    rw [both, fst, diag]
  have diag (x) : f x x = x := congrArg Prod.fst (d.split.diag (x, false))
  have l (x y z) : f (f x y) z = f x z := by
    have eq := d.split.left_pick (x, false) (y, false) (z, false)
    change op (op _ _) _ = op _ _ at eq
    rw [bits (x, false) (y, false), diag] at eq
    exact congrArg Prod.fst eq
  have r (x y z) : f x (f y z) = f x z := by
    have eq := d.split.right_pick (x, false) (y, false) (z, false)
    change op _ (op _ _) = op _ _ at eq
    rw [bits (y, false) (z, false), diag] at eq
    exact congrArg Prod.fst eq
  rcases projections f diag l r with keep | keep
  · exact .inl (Plant.Center.ext fun x y => by
      simpa only [keep, op, Plant.Center.top_pick, Prod.mk.eta] using bits x y)
  · exact .inr (Plant.Center.ext fun x y => by
      simpa only [keep, op, Plant.Center.bot_pick, Prod.mk.eta] using bits x y)

end Translations
end Rati.Physics.Embedded
