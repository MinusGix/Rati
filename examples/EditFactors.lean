/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.EditCost
public import Mathlib.Algebra.Group.Prod

/-!
# The same effects can support different decompositions

Charge separately for changes to two systems, or charge a single fee for
any joint change. The set of effects and its composition law stay fixed.
-/

@[expose] public section

namespace Rati.Physics.EditFactors.Examples

variable {M N : Type} [Monoid M] [Monoid N]

/-- Each nonidentity effect costs one tick. -/
noncomputable def tick (M : Type) [Monoid M] : Cost M := by
  classical
  exact {
    price := fun x => if x = 1 then 0 else 1
    free := by simp
    subadd := by
      intro x y
      by_cases h : x = 1
      · simp [h]
      · simp only [ite_eq_right h]
        split <;> omega }

/-- Allowing every change in one tick precludes *any* nontrivial additive split. -/
theorem no_split {L R : Set M} (h : (tick M).Split L R) :
    L = {1} ∨ R = {1} := by
  classical
  by_cases left : ∀ x ∈ L, x = 1
  · exact .inl (Set.ext fun x => ⟨left x, fun e => (show x = 1 from e) ▸ h.unitL⟩)
  push Not at left
  obtain ⟨x, hx, ne⟩ := left
  right
  ext y
  refine ⟨fun hy => ?_, fun e => (show y = 1 from e) ▸ h.unitR⟩
  change y = 1
  by_contra neq
  have eq := h.add x hx y hy
  simp only [tick, ite_eq_right ne, ite_eq_right neq] at eq
  split at eq <;> omega

/-- Charge independently for the two subsystems. -/
def serial (C : Cost M) (D : Cost N) : Cost (M × N) where
  price x := C.price x.1 + D.price x.2
  free x := by simp [Nat.add_eq_zero_iff, C.free, D.free, Prod.ext_iff]
  subadd x y := by
    rw [Prod.fst_mul, Prod.snd_mul]
    have l := C.subadd x.1 y.1
    have r := D.subadd x.2 y.2
    omega

/-- The two axes are now an additive split for arbitrary constituent costs. -/
theorem axes (C : Cost M) (D : Cost N) :
    (serial C D).Split {x | x.2 = 1} {y | y.1 = 1} where
  unitL := rfl
  unitR := rfl
  mulL := by rintro ⟨x, a⟩ (ha : a = 1) ⟨y, b⟩ (hb : b = 1); simp [ha, hb]
  mulR := by rintro ⟨a, x⟩ (ha : a = 1) ⟨b, y⟩ (hb : b = 1); simp [ha, hb]
  commute := by rintro ⟨x, a⟩ (ha : a = 1) ⟨b, y⟩ (hb : b = 1); simp [ha, hb]
  onto := by
    rintro ⟨x, y⟩
    exact ⟨(x, 1), rfl, (1, y), rfl, by simp⟩
  unique := by
    rintro ⟨x, a⟩ (ha : a = 1) ⟨b, y⟩ (hb : b = 1) ⟨u, c⟩ (hc : c = 1) ⟨d, v⟩ (hd : d = 1)
    simp [ha, hb, hc, hd]
  add := by
    rintro ⟨x, a⟩ (ha : a = 1) ⟨b, y⟩ (hb : b = 1)
    simp [serial, ha, hb, (C.free 1).mpr rfl, (D.free 1).mpr rfl]

end Rati.Physics.EditFactors.Examples
