/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Which initialization effects survive an unknown alignment?

A register has the same set of names in each external context. In the
absence of evidence about the alignment across contexts, consider all
ways of matching these names. One initial value must realize the whole
response, though the witness may depend on the chosen alignment.

For finite registers the exact obstruction is an injection assigning a
different bad cell to each initial value. It can always be realized by
permuting names independently in each context.
-/

@[expose] public section

namespace Rati.Physics.Labelling

variable {M I : Type} {V : I → Type} (run : M → (i : I) → V i)

abbrev Layout (I M : Type) := I → Equiv.Perm M

/-- The menu from setting one common label uniformly across contexts. -/
def menu (c : Layout I M) : Set ((i : I) → V i) :=
  {f | ∃ m, ∀ i, run (c i m) i = f i}

def possible : Set ((i : I) → V i) := {f | ∃ c, f ∈ menu run c}

def forced : Set ((i : I) → V i) := {f | ∀ c, f ∈ menu run c}

theorem possible_iff [Nonempty M] (f : (i : I) → V i) :
    f ∈ possible run ↔ ∀ i, ∃ m, run m i = f i := by
  classical
  constructor
  · rintro ⟨c, m, ok⟩ i
    exact ⟨_, ok i⟩
  · intro yes
    obtain ⟨base⟩ := ‹Nonempty M›
    choose m ok using yes
    exact ⟨fun i => Equiv.swap base (m i), base, fun i => by
      rw [Equiv.swap_apply_left]; exact ok i⟩

/-- An occurrence is indexed by both context and physical state. -/
def bad (f : (i : I) → V i) := {p : I × M // run p.2 p.1 ≠ f p.1}

variable {run} {f : (i : I) → V i}

/-- A failed layout assigns every label a distinct refuting occurrence. -/
theorem obstruction (c : Layout I M) (h : f ∉ menu run c) :
    Nonempty (M ↪ bad run f) := by
  have reject (m : M) : ∃ i, run (c i m) i ≠ f i := by
    by_contra! yes
    exact h ⟨m, yes⟩
  choose atIndex miss using reject
  let witness (m : M) : bad run f := ⟨(atIndex m, c (atIndex m) m), miss m⟩
  let recover (p : bad run f) := (c p.val.1).symm p.val.2
  have left : Function.LeftInverse recover witness := fun m => (c _).symm_apply_apply m
  exact ⟨⟨witness, left.injective⟩⟩

/-- Complete a prescribed injective list of label-to-cell assignments,
one context at a time. Only the assigned labels have to be finite. -/
theorem extend {P : Type} [Finite P] (label : P ↪ M) (cell : P ↪ bad run f) :
    ∃ c : Layout I M, ∀ p, c (cell p).val.1 (label p) = (cell p).val.2 := by
  let part (i : I) := {p : P // (cell p).val.1 = i}
  have same (i : I) : Function.Injective (fun p : part i => (cell p.val).val.2) := by
    intro a b eq
    exact Subtype.ext (cell.injective (Subtype.ext
      (Prod.ext (a.property.trans b.property.symm) eq)))
  have per (i : I) := Equiv.Perm.exists_extending_pair
    (fun p : part i => label p.val) _ (label.injective.comp Subtype.val_injective) (same i)
  choose c ok using per
  exact ⟨c, fun p => ok _ ⟨p, rfl⟩⟩

variable (run f)

theorem forced_iff [Finite M] :
    f ∈ forced run ↔ ¬ Nonempty (M ↪ bad run f) := by
  constructor
  · rintro ok ⟨cell⟩
    obtain ⟨c, eq⟩ := extend (Function.Embedding.refl M) cell
    obtain ⟨m, good⟩ := ok c
    have atCell := good (cell m).val.1
    exact (cell m).property (by rw [← eq m]; exact atCell)
  · exact fun no c => by_contra fun h => no (obstruction c h)

variable [Fintype M] [Fintype I] [∀ i, DecidableEq (V i)]

/-- Count mismatches in the observed table with multiplicity. -/
def misses : ℕ := ∑ i, (Finset.univ.filter fun m => run m i ≠ f i).card

instance badFintype : Fintype (bad run f) :=
  inferInstanceAs (Fintype {p : I × M // run p.2 p.1 ≠ f p.1})

theorem card_bad : Fintype.card (bad run f) = misses run f := by
  let e : bad run f ≃ Σ i, {m : M // run m i ≠ f i} :=
    ⟨fun p => ⟨p.val.1, p.val.2, p.property⟩,
      fun p => ⟨(p.1, p.2.val), p.2.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_subtype, misses]

theorem forced_iff_misses :
    f ∈ forced run ↔ misses run f < Fintype.card M := by
  rw [forced_iff, Function.Embedding.nonempty_iff_card_le, card_bad, not_le]

/-- How many labels work, counting distinct initializations with the
same effect separately. -/
def count (c : Layout I M) : ℕ := Fintype.card {m : M // ∀ i, run (c i m) i = f i}

theorem lower (c : Layout I M) : Fintype.card M - misses run f ≤ count run f c := by
  let lost := {m : M // ¬ ∀ i, run (c i m) i = f i}
  have miss (m : lost) : ∃ i, run (c i m.val) i ≠ f i := not_forall.mp m.property
  choose i badAt using miss
  let witness (m : lost) : bad run f := ⟨(i m, c (i m) m.val), badAt m⟩
  let recover (p : bad run f) := (c p.val.1).symm p.val.2
  have inj : Function.Injective witness := by
    intro a b eq
    have back (m) : recover (witness m) = m.val := (c _).symm_apply_apply _
    exact Subtype.ext ((back a).symm.trans ((congrArg recover eq).trans (back b)))
  have le := Fintype.card_le_of_injective witness inj
  rw [card_bad] at le
  unfold lost at le
  rw [Fintype.card_subtype_compl] at le
  unfold count
  omega

/-- The union bound on the number of successes is attained for every
response. This also computes the worst fraction of uniformly sampled
initial labels that would succeed, if a sampling rule is supplied. -/
theorem sharp : ∃ c, count run f c = Fintype.card M - misses run f := by
  by_cases room : misses run f ≤ Fintype.card M
  · obtain ⟨label⟩ : Nonempty (bad run f ↪ M) := by
      rwa [Function.Embedding.nonempty_iff_card_le, card_bad]
    obtain ⟨c, ok⟩ := extend label (Function.Embedding.refl (bad run f))
    let lost := {m : M // ¬ ∀ i, run (c i m) i = f i}
    have fails (p : bad run f) : ¬ ∀ i, run (c i (label p)) i = f i := by
      intro yes
      have e : c p.val.1 (label p) = p.val.2 := ok p
      exact p.property (e ▸ yes p.val.1)
    let w (p : bad run f) : lost := ⟨_, fails p⟩
    have le := Fintype.card_le_of_injective w
      (fun _ _ h => label.injective (congrArg Subtype.val h))
    unfold lost at le
    rw [card_bad, Fintype.card_subtype_compl] at le
    refine ⟨c, le_antisymm ?_ (lower run f c)⟩
    unfold count
    have := Fintype.card_subtype_le (fun m : M => ∀ i, run (c i m) i = f i)
    omega
  · have no : f ∉ forced run := mt (forced_iff_misses run f).mp (fun h => room h.le)
    obtain ⟨c, fail⟩ := not_forall.mp no
    refine ⟨c, ?_⟩
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge room), count, Fintype.card_eq_zero_iff]
    exact ⟨fun m => fail ⟨m.val, m.property⟩⟩

end Rati.Physics.Labelling
