/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlEffects
import Mathlib.Data.Fintype.Pi

/-!
# Arbitrary menus and unbounded deadlines

For an infinite menu there are two questions. Are the independent cuts
exactly all unions of a partition? Can one simultaneously make an arbitrary
choice in every part? We give exact criteria for both. A finite plant has
both properties even when the completion deadline can vary by intervention.
-/

@[expose] public section

namespace Rati.Physics.ControlFactors

variable {I : Type} {V : I → Type} (R : Set ((i : I) → V i))

/-- The distinctions no independent substitution can make. -/
def inseparable : Setoid I where
  r i j := ∀ B, Cut R B → (i ∈ B ↔ j ∈ B)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h B cut => (h B cut).symm,
    fun h g B cut => (h B cut).trans (g B cut)⟩

/-- The candidate partition agrees with the finite conflict construction
when subrequests have finite witnesses to failure. -/
theorem inseparable_eq (fin : FiniteCharacter R) : inseparable R = blocks R :=
  Setoid.ext fun _ _ => (block_iff fin).symm

def UnionClosed : Prop :=
  ∀ F : Set (Set I), (∀ B ∈ F, Cut R B) → Cut R (⋃₀ F)

theorem cut_class (h : UnionClosed R) (i : I) : Cut R {j | inseparable R i j} := by
  let F := {B | Cut R B ∧ i ∉ B}
  have eq : {j | inseparable R i j} = (⋃₀ F)ᶜ := by
    ext j
    constructor
    · rintro together ⟨B, ⟨cut, out⟩, hj⟩
      exact out ((together B cut).mpr hj)
    · intro outside B cut
      exact ⟨fun hi => by_contra fun hj => outside ⟨Bᶜ, ⟨cut.compl, fun n => n hi⟩, hj⟩,
        fun hj => by_contra fun hi => outside ⟨B, ⟨cut, hi⟩, hj⟩⟩
  rw [eq]
  exact (h F (fun _ mem => mem.1)).compl

theorem cuts_classified (h : UnionClosed R) (B : Set I) :
    Cut R B ↔ ∀ i ∈ B, ∀ j, inseparable R i j → j ∈ B := by
  refine ⟨fun c _ hi _ eq => (eq B c).mp hi, fun closed => ?_⟩
  let F := (fun i => {j | inseparable R i j}) '' B
  have eq : B = ⋃₀ F := by
    ext i
    constructor
    · exact fun hi => ⟨_, ⟨i, hi, rfl⟩, (inseparable R).refl i⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, path⟩
      exact closed j hj i path
  rw [eq]
  apply h
  rintro _ ⟨i, _, rfl⟩
  exact cut_class R h i

/-- Binary splicing always gives a Boolean algebra of cuts. Closure under
arbitrary unions is the exact extra requirement for a partition. -/
theorem partition_iff :
    (∃! parts : Setoid I, ∀ B, Cut R B ↔ ∀ i ∈ B, ∀ j, parts i j → j ∈ B) ↔
      UnionClosed R := by
  constructor
  · rintro ⟨parts, eq, _⟩ F each
    rw [eq]
    rintro i ⟨B, hB, hi⟩ j same
    exact ⟨B, hB, (eq B).mp (each B hB) i hi j same⟩
  · intro h
    refine ⟨inseparable R, cuts_classified R h, fun parts eq => ?_⟩
    apply Setoid.ext
    intro i j
    have cut : Cut R {k | parts i k} :=
      (eq _).mpr fun _ hi _ same => parts.trans hi same
    exact ⟨(eq _).mp (cut_class R h i) i ((inseparable R).refl _) j,
      fun together => (together _ cut).mp (parts.refl i)⟩

/-- Arbitrary simultaneous assembly is equivalent to contingent selection
on the quotient by all substitutable distinctions. -/
theorem assembly_iff :
    (∀ x, x ∈ R ↔ ∀ i, Fits R x {j | inseparable R i j}) ↔
      Selects R (Quotient.mk (inseparable R)) := by
  constructor
  · intro assemble f ok
    apply (assemble _).mpr
    exact fun i => ⟨_, ok (Quotient.mk _ i), fun j hj => by rw [Quotient.sound hj]⟩
  · intro select x
    refine ⟨fun mem _ => ⟨x, mem, fun _ _ => rfl⟩, fun localFit => ?_⟩
    unfold Fits at localFit
    choose y mem agree using localFit
    let q := Quotient.mk (inseparable R)
    have eq : (fun i => y (q i).out i) = x := funext fun i =>
      agree _ i (Quotient.exact (Quotient.out_eq (q i)))
    rw [← eq]
    exact select (fun u => y u.out) (fun u => mem _)

/-- A finite set of candidate implementations gives one refuting coordinate
per candidate. The coordinates themselves can be infinite. -/
theorem range_obstruction {K : Type} [Fintype K] (run : K → (i : I) → V i)
    {x : (i : I) → V i} {D : Set I} (bad : ¬ Fits (Set.range run) x D) :
    ∃ U : Finset I, ↑U ⊆ D ∧ U.card ≤ Fintype.card K ∧ ¬ Fits (Set.range run) x ↑U := by
  classical
  have miss (k : K) : ∃ i ∈ D, run k i ≠ x i := by
    by_contra! ok
    exact bad ⟨_, ⟨k, rfl⟩, ok⟩
  choose i inside diff using miss
  refine ⟨Finset.univ.image i, ?_, Finset.card_image_le, ?_⟩
  · intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact inside k
  · rintro ⟨_, ⟨k, rfl⟩, eq⟩
    exact diff k (eq _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))

end Rati.Physics.ControlFactors

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {S O A I : Type} {V : I → Type} (P : Plant S O A)
  (start : I → S) (read : (i : I) → S → V i)

/-- The chosen intervention can take any finite time. One time must still
serve all the physical trials of that intervention. -/
def anytime : Set ((i : I) → V i) :=
  Set.range fun x : P.Effect => fun i => read i (x.act (start i))

theorem anytime_iff (x : (i : I) → V i) :
    x ∈ P.anytime start read ↔ ∃ n, x ∈ P.menu n start read := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨p, eq⟩ := f.fastest
    exact ⟨_, p, by simp only [eq]⟩
  · rintro ⟨_, p, rfl⟩
    exact ⟨Effect.ofPlan P p, rfl⟩

theorem anytime_obstruction [Fintype S] {x : (i : I) → V i} {D : Set I}
    (bad : ¬ Fits (P.anytime start read) x D) :
    ∃ U : Finset I, ↑U ⊆ D ∧ U.card ≤ Fintype.card S ^ Fintype.card S ∧
      ¬ Fits (P.anytime start read) x ↑U := by
  classical
  have inj : Function.Injective (Effect.act (P := P)) :=
    fun _ _ eq => Effect.ext fun s => congrFun eq s
  let _ := Fintype.ofInjective _ inj
  obtain ⟨U, sub, size, fail⟩ := range_obstruction _ bad
  exact ⟨U, sub, size.trans (by simpa using Fintype.card_le_of_injective _ inj), fail⟩

theorem anytime_finiteCharacter [Finite S] : FiniteCharacter (P.anytime start read) := by
  let _ := Fintype.ofFinite S
  intro x D bad
  obtain ⟨U, sub, _, fail⟩ := P.anytime_obstruction start read bad
  exact ⟨U, sub, fail⟩

end Rati.Physics.Embedded.Plant
