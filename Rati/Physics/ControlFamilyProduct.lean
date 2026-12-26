/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFamilies
public import Rati.Physics.ControlCuts
public import Rati.Physics.ControlLimits

/-!
# Intrinsic factors for choices made once

The time course or other response profile is treated as one unit. When the
state space is finite, pairwise interchange is necessary and sufficient for
a unique finest product, with arbitrary choice of one response per factor.
For general spaces we give the exact additional assembly conditions.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ControlFamily

open ControlFactors

variable {S K T I : Type} {V : I → Type} (R : ControlFamily S K T)
  (view : (i : I) → S → V i)

/-- One implementation generates this entire observable profile. -/
def menu : Set ((i : I) → T → S → V i) :=
  Set.range fun k i t s => view i (R.run k t s)

theorem menu_finiteCharacter [Finite K] : FiniteCharacter (R.menu view) := by
  let _ := Fintype.ofFinite K
  intro x D bad
  obtain ⟨U, sub, _, impossible⟩ := range_obstruction _ bad
  exact ⟨U, sub, impossible⟩

/-- The proposed coordinates exhibit the selector as a cut. -/
def On (d : S → S → S) (B : Set I) : Prop :=
  ∀ x y, sameOn view B (d x y) x ∧ sameOn view Bᶜ (d x y) y

def Covers : Prop := ∀ d, R.Split d → ∃ B, On view d B

theorem compatible_of_cover (faithful : Function.Injective (fun s i => view i s))
    (all : R.Covers view) : R.Compatible := by
  intro d hd e he
  obtain ⟨_, a⟩ := all d hd
  obtain ⟨_, b⟩ := all e he
  exact Plant.Decomposition.interchange_of_selection a b faithful

/-- Common coordinates are a weaker requirement than a full product. -/
theorem common_iff [Nonempty S] :
    (∃ (I : Type) (V : I → Type) (view : (i : I) → S → V i),
      Function.Injective (fun s i => view i s) ∧ R.Covers view) ↔ R.Compatible := by
  constructor
  · rintro ⟨_, _, v, inj, all⟩
    exact R.compatible_of_cover v inj all
  · intro compat
    obtain ⟨base⟩ := ‹Nonempty S›
    obtain ⟨I, V, v, faithful, all⟩ := R.coordinated base
    exact ⟨I, V, v, faithful, fun d h => all (R.realize base ⟨d, h, compat d h⟩)⟩

/-- A complete Cartesian description of the original choices and states. -/
structure ProductView : Prop where
  faithful : Function.Injective (fun s i => view i s)
  varies : ∀ i, ∃ s t, view i s ≠ view i t
  localAt : ∀ i k t x y, view i x = view i y → view i (R.run k t x) = view i (R.run k t y)
  combine : Combines view
  controls : Combines (fun i k t s => view i (R.run k t s))
  covers : R.Covers view

def HasProduct : Prop :=
  ∃ (I : Type) (V : I → Type) (view : (i : I) → S → V i), R.ProductView view

variable {R view} {d : S → S → S} {B : Set I}

/-- Each visible component of the actual response family can be
substituted without reference to the other side. -/
theorem On.cut (onB : On view d B) (ok : R.Split d) : Cut (R.menu view) B := by
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  obtain ⟨m, eq⟩ := ok.merge k l
  refine ⟨m, funext fun i => ?_⟩
  by_cases hi : i ∈ B
  · rw [splice_inside hi]
    exact funext fun t => funext fun s =>
      (congrArg (view i) (eq t s)).trans ((onB ..).1 i hi)
  · rw [splice_outside hi]
    exact funext fun t => funext fun s =>
      (congrArg (view i) (eq t s)).trans ((onB ..).2 i hi)

namespace ProductView

variable (v : R.ProductView view)

include v

theorem compatible : R.Compatible := R.compatible_of_cover view v.faithful v.covers

/-- Every cut in a full product actually defines a selector. -/
theorem realizes (B : Set I) : ∃ d, R.Split d ∧ On view d B := by
  classical
  choose d eq using fun x y => v.combine (fun i => if i ∈ B then x else y)
  have sel (x y : S) (i : I) : view i (d x y) = if i ∈ B then view i x else view i y := by
    simpa only [apply_ite] using eq x y i
  refine ⟨d, ⟨?_, ?_, ?_, ?_⟩, fun x y => ⟨fun i hi => by simp [sel, hi],
    fun i hi => by simp [sel, show i ∉ B from hi]⟩⟩
  · exact fun x => v.faithful (funext fun i => by simp [sel])
  · intro x y z w
    apply v.faithful
    funext i
    by_cases hi : i ∈ B <;> simp [sel, hi]
  · intro k t x y
    apply v.faithful
    funext i
    by_cases hi : i ∈ B
    · simp only [sel, ite_eq_left hi]
      exact v.localAt i k t _ _ (by simp [sel, hi])
    · simp only [sel, ite_eq_right hi]
      exact v.localAt i k t _ _ (by simp [sel, hi])
  · intro k l
    obtain ⟨m, works⟩ := v.controls (fun i => if i ∈ B then k else l)
    refine ⟨m, fun t s => v.faithful (funext fun i => ?_)⟩
    by_cases hi : i ∈ B <;> simpa [sel, hi] using congrFun (congrFun (works i) t) s

theorem split_iff (d : S → S → S) : R.Split d ↔ ∃ B, On view d B := by
  refine ⟨v.covers d, ?_⟩
  rintro ⟨B, h⟩
  obtain ⟨e, ok, sel⟩ := v.realizes B
  have eq : d = e := by
    refine funext fun x => funext fun y => v.faithful (funext fun i => ?_)
    by_cases hi : i ∈ B
    · exact ((h x y).1 i hi).trans ((sel x y).1 i hi).symm
    · exact ((h x y).2 i hi).trans ((sel x y).2 i hi).symm
  exact eq.symm ▸ ok

theorem cuts (base : S) : (R.retractions base).CutView view := by
  refine ⟨v.faithful, v.varies, fun B => ?_, fun d =>
    v.covers _ (R.central_of_retraction base d).1⟩
  obtain ⟨d, ok, onB⟩ := v.realizes B
  let a := R.realize base ⟨d, ok, v.compatible d ok⟩
  exact Plant.Decomposition.On.parallel (d := a) onB v.faithful

/-- Any product yields the same factors, up to the unique relabelling of
nonconstant sites. In particular this removes the choice of reference. -/
theorem uniqueFactors (base : S) :
    ∃! e : I ≃ (R.retractions base).Factor, ∀ i, On view (e i).val.split.pick {i} :=
  (v.cuts base).uniqueFactors

theorem intrinsic (base : S) :
    R.ProductView (V := fun _ => S → S) (R.retractions base).coordinate := by
  let P := R.retractions base
  obtain ⟨e, eq⟩ := (v.cuts base).matchFactors
  have atSymm (a : P.Factor) (s t : S) :
      view (e.symm a) s = view (e.symm a) t ↔ P.coordinate a s = P.coordinate a t := by
    rw [eq, e.apply_symm_apply]
  refine ⟨(v.cuts base).separates, P.factor_varies, ?_, ?_, ?_, fun d h =>
    ⟨_, P.on_support ⟨R.realize base ⟨d, h, v.compatible d h⟩,
      (R.coordinated base).compatible _⟩⟩⟩
  · exact fun a k t x y same =>
      (atSymm a _ _).mp (v.localAt _ k t x y ((atSymm a _ _).mpr same))
  · intro f
    obtain ⟨s, ok⟩ := v.combine (f ∘ e)
    refine ⟨s, fun a => (atSymm a _ _).mp ?_⟩
    simpa using ok (e.symm a)
  · intro f
    obtain ⟨m, ok⟩ := v.controls (f ∘ e)
    refine ⟨m, fun a => funext fun t => funext fun s => (atSymm a _ _).mp ?_⟩
    simpa using congrFun (congrFun (ok (e.symm a)) t) s

end ProductView

variable (R) (base : S)

/-- The two finite character tests concern the original states and whole
profiles. There is no assumption that separate choices can be sequenced. -/
theorem hasProduct_iff [Nonempty K] :
    R.HasProduct ↔ R.Compatible ∧
      Function.Injective (fun s a => (R.retractions base).coordinate a s) ∧
      FiniteCharacter (states (V := fun _ => S → S) (R.retractions base).coordinate) ∧
      FiniteCharacter (R.menu (V := fun _ => S → S) (R.retractions base).coordinate) := by
  let _ : Nonempty S := ⟨base⟩
  let P := R.retractions base
  constructor
  · rintro ⟨_, _, _, v⟩
    have w := v.intrinsic base
    exact ⟨v.compatible, w.faithful, w.combine.finiteCharacter _, w.controls.finiteCharacter _⟩
  · rintro ⟨compat, inj, st, profiles⟩
    refine ⟨P.Factor, _, P.coordinate, inj, P.factor_varies, ?_,
      combines_of_finiteCharacter _ st (fun a => ((P.on_factor a).parallel inj).state),
      combines_of_finiteCharacter _ profiles (fun a => On.cut (P.on_factor a)
        (R.central_of_retraction base a.val.split).1), fun d h =>
          ⟨_, P.on_support ⟨R.realize base ⟨d, h, compat d h⟩,
            (R.coordinated base).compatible _⟩⟩⟩
    intro a k t x y same
    have ok := (R.central_of_retraction base a.val.split).1
    change a.val.split.left _ _
    rw [Plant.Decomposition.left_iff, ← ok.preserve, (a.val.split.left_iff x y).mp same]

theorem hasProduct_iff_compatible [Nonempty K] [Finite (R.retractions base).Center] :
    R.HasProduct ↔ R.Compatible := by
  rw [R.hasProduct_iff base]
  exact and_iff_left ⟨(R.retractions base).coordinate_injective,
    finiteCharacter_of_finite _, finiteCharacter_of_finite _⟩

theorem finite_product_iff [Nonempty K] [Nonempty S] [Finite S] :
    R.HasProduct ↔ R.Compatible := by
  obtain ⟨b⟩ := ‹Nonempty S›
  exact R.hasProduct_iff_compatible b

end Rati.Physics.Embedded.ControlFamily
