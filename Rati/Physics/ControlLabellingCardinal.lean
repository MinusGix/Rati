/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlLabelling
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# An exact test for arbitrary registers

With infinitely many labels it may be possible to assign a distinct
failure to each label yet impossible to extend those assignments to
permutations. The additional obstruction is local to a single column.
If the successes there outnumber all failures elsewhere, that column
forces at least one common success.
-/

@[expose] public section

namespace Rati.Physics.Labelling

open Cardinal

variable {M I : Type} {V : I → Type} (run : M → (i : I) → V i) (f : (i : I) → V i)

def hits (i : I) : Set M := {m | run m i = f i}

def missesAt (i : I) : Set M := (hits run f i)ᶜ

def elsewhere (i : I) := {p : bad run f // p.val.1 ≠ i}

variable {run f}

/-- If a layout fails, then even after satisfying one prescribed column
we can still assign distinct failures to all survivors. -/
theorem obstruction_at (i : I) (c : Layout I M) (h : f ∉ menu run c) :
    Nonempty (hits run f i ↪ elsewhere run f i) := by
  let name (m : hits run f i) := (c i).symm m.val
  have reject (m : hits run f i) : ∃ j, run (c j (name m)) j ≠ f j := by
    by_contra! yes
    exact h ⟨_, yes⟩
  choose j miss using reject
  have diff (m) : j m ≠ i := by
    intro eq
    apply miss m
    rw [eq]
    simp only [name, Equiv.apply_symm_apply]
    exact m.property
  let w (m) : elsewhere run f i := ⟨⟨(j m, c (j m) (name m)), miss m⟩, diff m⟩
  let recover (p : elsewhere run f i) := (c p.val.val.1).symm p.val.val.2
  have back (m) : recover (w m) = name m := (c _).symm_apply_apply _
  exact ⟨⟨w, fun a b eq => Subtype.ext ((c i).symm.injective
    ((back a).symm.trans ((congrArg recover eq).trans (back b))))⟩⟩

/-- A partial bijection with fewer assigned values than the size of the
register always extends to a full permutation. -/
private theorem extend_pair {P : Type} (u v : P → M) (hu : Function.Injective u)
    (hv : Function.Injective v) (small : #P < #M) :
    ∃ e : Equiv.Perm M, ∀ p, e (u p) = v p := by
  let a := Equiv.ofInjective u hu
  let b := a.symm.toEmbedding.trans ⟨v, hv⟩
  obtain ⟨e, eq⟩ := extend_function_of_lt b (by rwa [mk_range_eq u hu]) ⟨Equiv.refl _⟩
  refine ⟨e, fun p => (eq (a p)).trans ?_⟩
  exact congrArg v (a.symm_apply_apply p)

/-- Assign arbitrary distinct failures provided every used column has
strictly fewer failures than the register size. -/
private theorem small_columns {P : Type} (label : P ↪ M) (cell : P ↪ bad run f)
    (small : ∀ p, #(missesAt run f (cell p).val.1) < #M) :
    ∃ c : Layout I M, ∀ p, c (cell p).val.1 (label p) = (cell p).val.2 := by
  let part (i : I) := {p : P // (cell p).val.1 = i}
  have same (i : I) : Function.Injective (fun p : part i => (cell p.val).val.2) := by
    intro a b eq
    exact Subtype.ext (cell.injective (Subtype.ext
      (Prod.ext (a.property.trans b.property.symm) eq)))
  have per (i : I) : ∃ e : Equiv.Perm M, ∀ p : part i, e (label p.val) = (cell p.val).val.2 := by
    cases isEmpty_or_nonempty (part i) with
    | inl empty => exact ⟨Equiv.refl _, fun p => isEmptyElim p⟩
    | inr some =>
      obtain ⟨p⟩ := some
      refine extend_pair _ _ (label.injective.comp Subtype.val_injective) (same i) ?_
      let into (q : part i) : (missesAt run f i) :=
        ⟨(cell q.val).val.2, Eq.mp (congrArg
          (fun a => (cell q.val).val.2 ∈ missesAt run f a) q.property) (cell q.val).property⟩
      have inj : Function.Injective into := fun _ _ eq => same i (congrArg Subtype.val eq)
      exact lt_of_le_of_lt (mk_le_of_injective inj) (p.property ▸ small p.val)
  choose c ok using per
  exact ⟨c, fun p => ok _ ⟨p, rfl⟩⟩

/-- Two columns with full-size failure sets suffice to kill the
response. In the second column reserve a full-size unused set so that
the injection of successes from the first can be completed. -/
private theorem large_pair [Infinite M] {i j : I} (ne : i ≠ j)
    (l : #M ≤ #(missesAt run f i)) (r : #M ≤ #(missesAt run f j)) :
    f ∉ forced run := by
  classical
  have le : #(M ⊕ M) ≤ #(missesAt run f j) := by
    rw [← add_def, add_mk_eq_self]
    exact r
  obtain ⟨twice⟩ := (le_def ..).mp le
  let fail : hits run f i ↪ M := ⟨fun m => (twice (.inl m.val)).val, fun _ _ eq =>
    Subtype.ext (Sum.inl.inj (twice.injective (Subtype.ext eq)))⟩
  let rest (m : M) : ((Set.range fail)ᶜ : Set M) := ⟨(twice (.inr m)).val, by
    rintro ⟨x, eq⟩
    have diff : Sum.inl x.val = Sum.inr m := twice.injective (Subtype.ext eq)
    contradiction⟩
  have inj : Function.Injective rest := by
    intro x y eq
    have same := congrArg Subtype.val eq
    exact Sum.inr.inj (twice.injective (Subtype.ext same))
  have same : #(missesAt run f i) = #((Set.range fail)ᶜ : Set M) :=
    (le_antisymm (mk_set_le _) l).trans (le_antisymm (mk_le_of_injective inj) (mk_set_le _))
  obtain ⟨p, ok⟩ := extend_function fail (Cardinal.eq.mp same)
  let c : Layout I M := fun t => if t = j then p else Equiv.refl _
  intro all
  obtain ⟨m, good⟩ := all c
  have hit : m ∈ hits run f i := by simpa [c, ne, hits] using good i
  have miss : p m ∉ hits run f j := by
    rw [show p m = _ from ok ⟨m, hit⟩]
    exact (twice (.inl m)).property
  exact miss (by simpa [c, hits] using good j)

variable (run f)

/-- Exact arbitrary-cardinality criterion. The first alternative also
handles the empty context set. -/
theorem forced_iff_cardinal :
    f ∈ forced run ↔ #(bad run f) < #M ∨ ∃ i, #(elsewhere run f i) < #(hits run f i) := by
  classical
  constructor
  · intro all
    cases finite_or_infinite M with
    | inl fin => exact Or.inl (lt_of_not_ge fun h =>
        (forced_iff run f).mp all ((le_def ..).mp h))
    | inr inf =>
      by_cases big : ∃ i, #M ≤ #(missesAt run f i)
      · obtain ⟨i, large⟩ := big
        have small (j : I) (ne : j ≠ i) : #(missesAt run f j) < #M :=
          lt_of_not_ge fun h => large_pair ne h large all
        right
        refine ⟨i, lt_of_not_ge fun le => ?_⟩
        obtain ⟨matchCell⟩ := (le_def ..).mp le
        let cell := matchCell.trans (Function.Embedding.subtype _)
        obtain ⟨c, ok⟩ := small_columns (Function.Embedding.subtype _) cell
          (fun p => small _ (matchCell p).property)
        obtain ⟨m, yes⟩ := all (Function.update c i (Equiv.refl _))
        have mem : m ∈ hits run f i := by simpa [hits] using yes i
        let p : hits run f i := ⟨m, mem⟩
        have eq := yes (cell p).val.1
        have nz : (cell p).val.1 ≠ i := (matchCell p).property
        rw [Function.update_of_ne nz] at eq
        exact (cell p).property (by rw [← ok p]; exact eq)
      · push Not at big
        left
        refine lt_of_not_ge fun le => ?_
        obtain ⟨cell⟩ := (le_def ..).mp le
        obtain ⟨c, ok⟩ := small_columns (Function.Embedding.refl M) cell (fun _ => big _)
        obtain ⟨m, yes⟩ := all c
        exact (cell m).property (by rw [← ok m]; exact yes _)
  · intro crit c
    by_contra no
    rcases crit with lt | ⟨i, lt⟩
    · exact lt.not_ge ((le_def ..).mpr (obstruction c no))
    · exact lt.not_ge ((le_def ..).mpr (obstruction_at i c no))

/-- With at least one context, a single comparison of one column
against the others covers both finite and infinite cases. -/
theorem forced_iff_dominates [Nonempty I] :
    f ∈ forced run ↔ ∃ i, #(elsewhere run f i) < #(hits run f i) := by
  classical
  rw [forced_iff_cardinal]
  refine or_iff_right_of_imp fun small => ?_
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨i, lt_of_not_ge fun le => ?_⟩
  obtain ⟨e⟩ := (le_def ..).mp le
  let w : hits run f i ⊕ missesAt run f i → bad run f :=
    Sum.elim (fun x => (e x).val) (fun y => ⟨(i, y.val), y.property⟩)
  have inj : Function.Injective w := by
    rintro (a | a) (b | b) eq
    · exact congrArg Sum.inl (e.injective (Subtype.ext eq))
    · exact ((e a).property (congrArg (fun p => p.val.1) eq)).elim
    · exact ((e b).property (congrArg (fun p => p.val.1) eq.symm)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun p => p.val.2) eq))
  apply small.not_ge
  rw [← mk_sum_compl (hits run f i), add_def]
  exact mk_le_of_injective inj

end Rati.Physics.Labelling
