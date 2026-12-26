/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlIntrinsic

/-!
# Existence and uniqueness of unrestricted products

A presentation by independent, nonconstant coordinates shall realize every
combination of individually available states, and of individually available
transformations at each deadline. It must also account for all valid splits.
We show that its coordinates have to be exactly the central atoms, and
give a test involving only these atoms and the one-tick effect menu.
-/

@[expose] public section

namespace Rati.Physics

namespace ControlFactors

variable {I K : Type} {V : I → Type} (out : (i : I) → K → V i)

/-- Assemble choices of one representative from each coordinate. -/
def Combines : Prop := ∀ f : I → K, ∃ k, ∀ i, out i k = out i (f i)

theorem Combines.cut (assemble : Combines out) (B : Set I) :
    Cut (Set.range (fun k i => out i k)) B := by
  classical
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨k, eq⟩ := assemble (fun i => if i ∈ B then x else y)
  refine ⟨k, funext fun i => ?_⟩
  by_cases a : i ∈ B <;> simpa [a, splice] using eq i

theorem Combines.finiteCharacter [Nonempty K] (assemble : Combines out) :
    FiniteCharacter (Set.range (fun k i => out i k)) := by
  classical
  intro x D bad
  obtain ⟨k₀⟩ := ‹Nonempty K›
  by_contra! ok
  have one (i : I) : ∃ k, i ∈ D → out i k = x i := by
    by_cases hi : i ∈ D
    · obtain ⟨_, ⟨k, rfl⟩, eq⟩ := ok {i} (by simpa)
      exact ⟨k, fun _ => eq i (by simp)⟩
    · exact ⟨k₀, fun h => (hi h).elim⟩
  choose f works using one
  obtain ⟨k, eq⟩ := assemble f
  exact bad ⟨_, ⟨k, rfl⟩, fun i hi => (eq i).trans (works i hi)⟩

theorem combines_of_finiteCharacter [Nonempty K]
    (fin : FiniteCharacter (Set.range (fun k i => out i k)))
    (one : ∀ i, Cut (Set.range (fun k i => out i k)) {i}) : Combines out := by
  intro f
  obtain ⟨k, eq⟩ := (mem_iff_singletons fin (Set.range_nonempty _) one
    (fun i => out i (f i))).mpr fun i => ⟨_, ⟨f i, rfl⟩, rfl⟩
  exact ⟨k, fun i => congrFun eq i⟩

end ControlFactors

namespace Embedded.Plant

open ControlFactors

variable {S O A I : Type} {P : Plant S O A} {V : I → Type}
  {view : (i : I) → S → V i}

/-- Match each prescribed program at its own output, on all states. -/
def CombinesAt (P : Plant S O A) (view : (i : I) → S → V i) (n : ℕ) : Prop :=
  Combines (fun i (p : Plan O A n) s => view i (p.run P s))

/-- Independent first moves extend to simultaneous independent programs
by induction, using autonomy when the combined move changes other sites. -/
theorem CombinesAt.all (one : P.CombinesAt view 1)
    (autonomous : ∀ i, P.Autonomous (Setoid.ker (view i))) (n : ℕ) :
    P.CombinesAt view n := by
  have raw (a : I → A) (o : O) : ∃ b, ∀ i s, P.sense s = o →
      view i (P.advance s b) = view i (P.advance s (a i)) := by
    obtain ⟨r, eq⟩ := one (fun i => Plan.finish (a i) [])
    cases r with
    | step send next =>
      refine ⟨send o, fun i s seen => ?_⟩
      have h := congrFun (eq i) s
      cases e : next o
      simp only [Plan.run, Plan.finish, seen, e] at h
      exact h
  induction n with
  | zero =>
    intro f
    refine ⟨.done, fun i => ?_⟩
    cases f i
    rfl
  | succ n ih =>
    intro f
    have step (i : I) : ∃ a k, f i = Plan.step a k := by
      cases f i
      exact ⟨_, _, rfl⟩
    choose a k shape using step
    choose send first using fun o => raw (fun i => a i o) o
    choose next rest using fun o => ih (fun i => k i o)
    refine ⟨.step send next, fun i => funext fun s => ?_⟩
    simp only [shape, Plan.run]
    let o := P.sense s
    exact (congrFun (rest o i) _).trans
      (autonomous i n (k i o) _ _ (first o i s rfl))

/-- An unrestricted product that also displays every possible decomposition.
Exclude constant coordinates so that each site carries real information. -/
structure ProductView (P : Plant S O A) (view : (i : I) → S → V i) : Prop where
  faithful : Function.Injective (fun s i => view i s)
  varies : ∀ i, ∃ s t, view i s ≠ view i t
  localAt : ∀ i, P.Autonomous (Setoid.ker (view i))
  combine : Combines view
  controls : ∀ n, P.CombinesAt view n
  covers : ∀ d : P.Decomposition, ∃ B, d.On view B

/-- Every subset defines a split, and these are all the splits. This
does not require assembling infinitely many separate inputs at once. -/
structure CutView (P : Plant S O A) (view : (i : I) → S → V i) : Prop where
  faithful : Function.Injective (fun s i => view i s)
  varies : ∀ i, ∃ s t, view i s ≠ view i t
  parallel : ∀ B, P.Parallel view B
  covers : ∀ d : P.Decomposition, ∃ B, d.On view B

namespace ProductView

variable (v : P.ProductView view)

include v in
theorem parallel (B : Set I) : P.Parallel view B := by
  have aut (D : Set I) : P.Autonomous (sameOn view D) :=
    fun n p s t h i hi => v.localAt i n p s t (h i hi)
  exact ⟨v.combine.cut _ B, aut _, aut _, fun n => (v.controls n).cut _ B⟩

include v in
theorem cuts : P.CutView view := ⟨v.faithful, v.varies, v.parallel, v.covers⟩

end ProductView

namespace CutView

variable (v : P.CutView view)

include v in
theorem common : P.CommonCoordinates := ⟨I, V, view, v.faithful, v.covers⟩

include v in
theorem realizes (B : Set I) : ∃ d : P.Center, d.split.On view B := by
  obtain ⟨d, onB, _⟩ := (P.parallel_iff_decomposition v.faithful B).mp (v.parallel B)
  exact ⟨⟨d, v.common.compatible d⟩, onB⟩

include v in
theorem le_iff {d e : P.Center} {B D : Set I} (left : d.split.On view B)
    (right : e.split.On view D) : d ≤ e ↔ B ⊆ D := by
  rw [Center.le_iff, left.left_eq v.faithful, right.left_eq v.faithful]
  refine ⟨fun h i hi => ?_, fun sub s t eq i hi => eq i (sub hi)⟩
  by_contra out
  obtain ⟨s, t, diff⟩ := v.varies i
  exact diff ((h _ _ (right s t).1 i hi).symm.trans ((right s t).2 i out))

include v in
/-- Every collection of sites determines a different split. -/
theorem powerset : Nonempty (P.Center ≃o Set I) := by
  choose d ok using v.realizes
  have mono (B D) : d B ≤ d D ↔ B ≤ D := v.le_iff (ok B) (ok D)
  have inj : Function.Injective d := fun _ _ eq =>
    le_antisymm ((mono ..).mp eq.le) ((mono ..).mp eq.ge)
  have onto : Function.Surjective d := by
    intro e
    obtain ⟨B, act⟩ := v.covers e.split
    exact ⟨B, le_antisymm ((v.le_iff (ok B) act).mpr Set.Subset.rfl)
      ((v.le_iff act (ok B)).mpr Set.Subset.rfl)⟩
  exact ⟨(OrderIso.ofBijective d ⟨inj, onto⟩ mono).symm⟩

private theorem empty : (⊥ : P.Center).split.On view ∅ :=
  fun _ _ => ⟨fun _ hi => hi.elim, fun _ _ => rfl⟩

include v in
theorem atom (i : I) : ∃ a : P.Factor, a.val.split.On view {i} := by
  obtain ⟨d, hi⟩ := v.realizes {i}
  have nz : d ≠ ⊥ := fun eq => (v.le_iff hi empty).mp eq.le (Set.mem_singleton i)
  have atom : IsAtom d := by
    refine ⟨nz, fun e lt => ?_⟩
    obtain ⟨B, onB⟩ := v.covers e.split
    have sub := (v.le_iff onB hi).mp lt.le
    apply bot_unique
    apply (v.le_iff onB empty).mpr
    intro j hj
    have eq : j = i := sub hj
    subst j
    exact (lt.not_ge ((v.le_iff hi onB).mpr (Set.singleton_subset_iff.mpr hj))).elim
  exact ⟨⟨d, atom⟩, hi⟩

include v in
/-- There is exactly one relabeling taking sites to their central factors. -/
theorem uniqueFactors : ∃! e : I ≃ P.Factor, ∀ i, (e i).val.split.On view {i} := by
  choose f spec using v.atom
  have inj : Function.Injective f := by
    intro i j eq
    exact (v.le_iff (spec i) (spec j)).mp (congrArg Subtype.val eq).le (Set.mem_singleton i)
  have surj : Function.Surjective f := by
    intro a
    obtain ⟨B, act⟩ := v.covers a.val.split
    have nonempty : B.Nonempty := by
      by_contra! bad
      apply a.property.ne_bot
      apply bot_unique
      exact (v.le_iff act empty).mpr bad.le
    obtain ⟨i, hi⟩ := nonempty
    exact ⟨i, Subtype.ext ((a.property.le_iff_eq (f i).property.ne_bot).mp
      ((v.le_iff (spec i) act).mpr (Set.singleton_subset_iff.mpr hi)))⟩
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, spec, fun g hg => Equiv.ext fun i => ?_⟩
  exact Subtype.ext (le_antisymm
    ((v.le_iff (hg i) (spec i)).mpr Set.Subset.rfl)
    ((v.le_iff (spec i) (hg i)).mpr Set.Subset.rfl))

include v in
/-- Equality of coordinate values in any product presentation coincides
with equality of the corresponding intrinsic factors. -/
theorem matchFactors :
    ∃ e : I ≃ P.Factor, ∀ i s t, view i s = view i t ↔
      P.coordinate (e i) s = P.coordinate (e i) t := by
  obtain ⟨e, ok, _⟩ := v.uniqueFactors
  refine ⟨e, fun i s t => ?_⟩
  change _ ↔ (e i).val.split.left s t
  rw [(ok i).left_eq v.faithful]
  exact ⟨fun h j hj => (show j = i from hj).symm ▸ h, fun h => h i rfl⟩

end CutView

/-- The candidate independent coordinates are available before any
finiteness, coverage or reachability hypothesis. -/
abbrev AtomicProduct (P : Plant S O A) :=
  P.ProductView (V := fun _ => S → S) P.coordinate

theorem factor_varies (P : Plant S O A) (a : P.Factor) :
    ∃ s t, P.coordinate a s ≠ P.coordinate a t := by
  by_contra! same
  exact a.property.ne_bot (Center.ext fun x y => (a.val.split.left_iff x y).mp (same x y))

theorem ProductView.intrinsic (v : P.ProductView view) : P.AtomicProduct := by
  obtain ⟨e, eq⟩ := v.cuts.matchFactors
  have atSymm (a : P.Factor) (s t : S) :
      view (e.symm a) s = view (e.symm a) t ↔ P.coordinate a s = P.coordinate a t := by
    rw [eq, e.apply_symm_apply]
  refine ⟨?_, P.factor_varies, fun a => a.val.split.autonomous, ?_, ?_, fun d =>
    ⟨_, P.on_support ⟨d, v.cuts.common.compatible d⟩⟩⟩
  · exact fun s t same => v.faithful
      (funext fun i => (eq i s t).mpr (congrFun same (e i)))
  · intro f
    obtain ⟨s, ok⟩ := v.combine (f ∘ e)
    refine ⟨s, fun a => (atSymm a _ _).mp ?_⟩
    simpa using ok (e.symm a)
  · intro n f
    obtain ⟨p, ok⟩ := v.controls n (f ∘ e)
    refine ⟨p, fun a => funext fun s => (atSymm a _ _).mp ?_⟩
    simpa using congrFun (ok (e.symm a)) s

/-- Existence of an unrestricted product with no prior choice of sites. -/
def HasProduct (P : Plant S O A) : Prop :=
  ∃ (I : Type) (V : I → Type) (view : (i : I) → S → V i), P.ProductView view

theorem hasProduct_iff_atomic (P : Plant S O A) : P.HasProduct ↔ P.AtomicProduct := by
  refine ⟨?_, fun h => ⟨P.Factor, _, P.coordinate, h⟩⟩
  rintro ⟨_, _, _, h⟩
  exact h.intrinsic

section Test

variable (P) [Nonempty S] [Nonempty A]

/-- The four conditions test the actual plant. The first permits all
products to be described together. The second rules out state distinctions
invisible on the atoms. The last two promote finite to arbitrary assembly. -/
theorem hasProduct_iff : P.HasProduct ↔
    (∀ d e : P.Decomposition, d.Compatible e) ∧
    Function.Injective (fun s a => P.coordinate a s) ∧
    FiniteCharacter (states (V := fun _ => S → S) P.coordinate) ∧
    FiniteCharacter (P.effects (V := fun _ => S → S) P.coordinate 1) := by
  rw [hasProduct_iff_atomic]
  let coord : P.Factor → S → S → S := P.coordinate
  let _ : Nonempty (Plan O A 1) := ⟨Plan.finish (Classical.arbitrary A) []⟩
  constructor
  · intro v
    exact ⟨v.cuts.common.compatible, v.faithful, v.combine.finiteCharacter _,
      (v.controls 1).finiteCharacter _⟩
  · rintro ⟨all, inj, st, step⟩
    have one (a : P.Factor) : P.Parallel (V := fun _ => S → S) coord {a} :=
      (P.on_factor a).parallel inj
    have localAt (a : P.Factor) : P.Autonomous (Setoid.ker (coord a)) :=
      a.val.split.autonomous
    have first : P.CombinesAt (V := fun _ => S → S) coord 1 :=
      combines_of_finiteCharacter _ step fun a => (one a).merge 1
    exact ⟨inj, P.factor_varies, localAt,
      combines_of_finiteCharacter _ st (fun a => (one a).state),
      first.all localAt, fun d => ⟨_, P.on_support ⟨d, all d⟩⟩⟩

/-- A finite command alphabet already guarantees finite character of
the effect menu, including across infinitely many coordinates. -/
theorem hasProduct_iff_finite_commands [Finite A] :
    P.HasProduct ↔ P.CommonCoordinates ∧
      Function.Injective (fun s a => P.coordinate a s) ∧
      FiniteCharacter (states (V := fun _ => S → S) P.coordinate) := by
  rw [hasProduct_iff, commonCoordinates_iff]
  have fin : FiniteCharacter (P.effects (V := fun _ => S → S) P.coordinate 1) :=
    P.sites_finiteCharacter 1 id _
  exact and_congr_right fun _ => and_congr_right fun _ => and_iff_left fin

/-- On a finite center, pairwise interchange is the only obstruction. -/
theorem hasProduct_iff_interchange [Finite P.Center] :
    P.HasProduct ↔ ∀ d e : P.Decomposition, d.Compatible e := by
  rw [hasProduct_iff]
  exact and_iff_left ⟨P.coordinate_injective, finiteCharacter_of_finite _,
    finiteCharacter_of_finite _⟩

end Test
end Embedded.Plant
end Rati.Physics
