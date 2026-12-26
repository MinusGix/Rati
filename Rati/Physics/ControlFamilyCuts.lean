/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFamilyProduct

/-!
# Recognizing factors of families of responses

In a finite list of proposed coordinates, it suffices to exhibit each
singleton as a valid split and show that all splits select coordinates.
A binary observation whose two fibers are closed under a split has to
come entirely from one side. Equalizers of two responses are closed.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ControlFamily

open ControlFactors

variable {S K T I : Type} {R : ControlFamily S K T} {d : S → S → S}
  {V : I → Type} {view : (i : I) → S → V i}

theorem Split.equalizer (h : R.Split d) {a b : K} {t u : T} {x y : S}
    (l : R.run a t x = R.run b u x) (r : R.run a t y = R.run b u y) :
    R.run a t (d x y) = R.run b u (d x y) := by
  rw [h.preserve, h.preserve, l, r]

/-- If a row and a column both vary, each contains the value opposite
to that at their intersection. Recombine these two opposite values. -/
theorem Split.binary (h : R.Split d) (f : S → Bool)
    (closed : ∀ x y, f x = f y → f (d x y) = f x) :
    (∀ x y, f (d x y) = f x) ∨ ∀ x y, f (d x y) = f y := by
  by_contra! bad
  obtain ⟨⟨x, y, l⟩, z, w, r⟩ := bad
  have row : ∃ v, f (d x v) ≠ f (d x w) := by
    by_contra! same
    exact l (by rw [same y, ← same x, h.diag])
  have col : ∃ u, f (d u w) ≠ f (d x w) := by
    by_contra! same
    exact r (by rw [same z, ← same w, h.diag])
  obtain ⟨v, a⟩ := row
  obtain ⟨u, b⟩ := col
  have eq := (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ a b
  exact a ((closed _ _ eq).symm.trans (congrArg f (h.rect x v u w)))

theorem On.state {B : Set I} (onB : On view d B) : Cut (states view) B := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  refine ⟨d x y, funext fun i => ?_⟩
  by_cases hi : i ∈ B
  · rw [splice_inside hi]
    exact (onB x y).1 i hi
  · rw [splice_outside hi]
    exact (onB x y).2 i hi

/-- No finiteness assumption on the states or on the implementation menu. -/
theorem ProductView.of_singletons [Finite I] [Nonempty S] [Nonempty K]
    (faithful : Function.Injective (fun s i => view i s))
    (varies : ∀ i, ∃ x y, view i x ≠ view i y)
    (one : ∀ i, ∃ d, R.Split d ∧ On view d {i})
    (all : R.Covers view) : R.ProductView view := by
  choose pick valid sel using one
  refine ⟨faithful, varies, ?_, combines_of_finiteCharacter _ (finiteCharacter_of_finite _)
    (fun i => (sel i).state), combines_of_finiteCharacter _ (finiteCharacter_of_finite _)
      (fun i => (sel i).cut (valid i)), all⟩
  intro i k t x y same
  have eq : pick i x y = y := by
    apply faithful
    funext j
    by_cases hi : j = i
    · subst j
      exact ((sel i x y).1 i rfl).trans same
    · exact (sel i x y).2 j hi
  have keep := (sel i (R.run k t x) (R.run k t y)).1 i rfl
  rw [← (valid i).preserve, eq] at keep
  exact keep.symm

end Rati.Physics.Embedded.ControlFamily
