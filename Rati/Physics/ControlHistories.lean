/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFamilyProduct
public import Rati.Physics.ControlSeeds
import Mathlib.Data.Fintype.EquivFin

/-!
# One initialization for the whole history

Keeping a single choice across time can impose constraints invisible in
every individual deadline menu. A rectangular selector allows us to check
a proposed splice by comparing two pairs of observations. A linear bound
in the joint state count suffices, by refinement of observation classes.
-/

@[expose] public section

namespace Rati.Physics

variable {S X Y M K T : Type}

/-- Agreement on input words shorter than N-1 suffices for an N-state
machine. If the partition by output prefixes ever stops refining, adding
one input at the front shows that it will never refine again. Neither
the input nor the output alphabet has to be finite. -/
theorem fold_equal_iff {A : Type} [Fintype X] (step : X → A → X) (read : X → Y) (x y : X) :
    (∀ w : List A, read (w.foldl step x) = read (w.foldl step y)) ↔
      ∀ w : List A, w.length < Fintype.card X - 1 →
        read (w.foldl step x) = read (w.foldl step y) := by
  classical
  refine ⟨fun all w _ => all w, fun tests => ?_⟩
  let key (n : ℕ) (z : X) (w : {v : List A // v.length < n}) := read (w.val.foldl step z)
  let codes (n : ℕ) := Set.range (key n)
  let _ (n : ℕ) : Fintype (codes n) :=
    Fintype.ofSurjective (Set.rangeFactorization (key n)) Set.rangeFactorization_surjective
  have stable : ∃ n < Fintype.card X,
      ∀ u v, key n u = key n v → key (n + 1) u = key (n + 1) v := by
    by_contra! grows
    have inc (n : ℕ) (lt : n < Fintype.card X) :
        Fintype.card (codes n) < Fintype.card (codes (n + 1)) := by
      let trunc (z : codes (n + 1)) : codes n := by
        refine ⟨(fun i => z.val ⟨i.val, Nat.lt_succ_of_lt i.property⟩), ?_⟩
        obtain ⟨s, eq⟩ := z.property
        exact ⟨s, by rw [← eq]⟩
      apply Fintype.card_lt_of_surjective_not_injective trunc
      · rintro ⟨_, s, rfl⟩
        exact ⟨Set.rangeFactorization (key (n + 1)) s, rfl⟩
      · obtain ⟨u, v, same, diff⟩ := grows n lt
        intro inj
        apply diff
        exact congrArg Subtype.val (inj
          (a₁ := Set.rangeFactorization (key (n + 1)) u)
          (a₂ := Set.rangeFactorization (key (n + 1)) v) (Subtype.ext same))
    have many (n : ℕ) (hn : n ≤ Fintype.card X) : n < Fintype.card (codes n) := by
      induction n with
      | zero => exact Fintype.card_pos_iff.mpr ⟨Set.rangeFactorization _ x⟩
      | succ n ih => exact lt_of_le_of_lt (ih (by omega)) (inc n hn)
    exact (many _ le_rfl).not_ge
      (Fintype.card_le_of_surjective _ (Set.rangeFactorization_surjective (f := key _)))
  obtain ⟨n, lt, same⟩ := stable
  have extend (w : List A) : ∀ u v, key n u = key n v →
      read (w.foldl step u) = read (w.foldl step v) := by
    induction w with
    | nil => exact fun u v eq => congrFun (same u v eq) ⟨[], Nat.succ_pos _⟩
    | cons a w ih =>
      intro u v eq
      exact ih (step u a) (step v a) (funext fun q =>
        congrFun (same u v eq) ⟨a :: q.val, Nat.succ_lt_succ q.property⟩)
  exact fun w => extend w x y (funext fun i => tests i.val (by have := i.property; omega))

/-- A deterministic machine with N states needs at most N-1 observed
positions, starting at zero, to distinguish any distinguishable pair. -/
theorem history_equal_iff [Fintype X] (step : X → X) (read : X → Y) (x y : X) :
    (∀ n, read (history step x n) = read (history step y n)) ↔
    ∀ n < Fintype.card X - 1, read (history step x n) = read (history step y n) := by
  let tick (z : X) (_ : Unit) := step z
  have eq (w : List Unit) (z : X) : w.foldl tick z = history step z w.length := by
    induction w generalizing z with
    | nil => rfl
    | cons _ w ih => exact ih (step z)
  refine ⟨fun all n _ => all n, fun tests n => ?_⟩
  have ok := (fold_equal_iff tick read x y).mpr (fun w hw => by
    rw [eq, eq]
    exact tests _ hw)
  simpa only [eq, List.length_replicate] using ok (List.replicate n ())

namespace Embedded.ControlFamily

variable (R : ControlFamily S K T)

/-- A weaker experiment. A new implementation can be chosen for each
tag, though still without knowing the hidden starting state. -/
def separate : ControlFamily S (T → K) T := ⟨fun k t => R.run (k t) t⟩

theorem separate_split_iff (d : S → S → S) :
    R.separate.Split d ↔
      (∀ x, d x x = x) ∧ (∀ x y z w, d (d x y) (d z w) = d x w) ∧
      (∀ k t x y, R.run k t (d x y) = d (R.run k t x) (R.run k t y)) ∧
      ∀ t i j, ∃ k, ∀ s, R.run k t s = d (R.run i t s) (R.run j t s) := by
  constructor
  · intro h
    refine ⟨h.diag, h.rect, fun k => h.preserve (fun _ => k), fun t i j => ?_⟩
    obtain ⟨k, eq⟩ := h.merge (fun _ => i) (fun _ => j)
    exact ⟨k t, eq t⟩
  · rintro ⟨diag, rect, keep, merge⟩
    refine ⟨diag, rect, fun k t => keep (k t) t, fun i j => ?_⟩
    choose k ok using fun t => merge t (i t) (j t)
    exact ⟨k, ok⟩

theorem Split.separate {R : ControlFamily S K T} {d : S → S → S} (h : R.Split d) :
    R.separate.Split d := by
  refine (R.separate_split_iff d).mpr ⟨h.diag, h.rect, h.preserve, fun t i j => ?_⟩
  obtain ⟨k, ok⟩ := h.merge i j
  exact ⟨k, ok t⟩

end Embedded.ControlFamily

namespace Embedded.ClosedSystem

variable (F : ClosedSystem M S) (seeds : Set M)

/-- A fixed initial register across all times and hidden starts. -/
def trajectories : ControlFamily S seeds ℕ := ⟨fun m n => F.run n m.val⟩

/-- For complete initializations, the weaker experiment recovers
exactly the decompositions of the least interface. -/
theorem deadline_split_iff (full : F.Complete seeds) (d : S → S → S) :
    (F.trajectories seeds).separate.Split d ↔ ∃ a : F.induced.Decomposition, a.pick = d := by
  rw [ControlFamily.separate_split_iff]
  constructor
  · rintro ⟨diag, rect, keep, merge⟩
    refine ⟨⟨d, diag, rect, ?_, ?_⟩, rfl⟩
    · intro n f ok
      obtain ⟨m, hm, rfl⟩ := full n f ok
      exact keep ⟨m, hm⟩ n
    · intro n f g hf hg
      obtain ⟨i, hi, rfl⟩ := full n f hf
      obtain ⟨j, hj, rfl⟩ := full n g hg
      obtain ⟨k, eq⟩ := merge n ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨_, (F.implements n k.val).choose_spec.trans (funext eq)⟩
  · rintro ⟨a, rfl⟩
    refine ⟨a.diag, a.rect, fun m n => a.preserve n _ (F.implements n m.val), fun n i j => ?_⟩
    obtain ⟨k, hk, eq⟩ := full n _ (a.merge _ _ _ (F.implements n i.val) (F.implements n j.val))
    exact ⟨⟨k, hk⟩, fun s => congrFun eq s⟩

/-- Observe just the first L positions. The register must still be
the same across the whole observation. -/
def tracePrefix (L : ℕ) : ControlFamily S seeds (Fin L) := ⟨fun m n => F.run n.val m.val⟩

variable [Fintype M] [Fintype S]

/-- A rectangular equation is equality on two projections. Each can be
checked by distinguishing states of just the original machine. -/
private theorem extend_pick (d : S → S → S) (diag : ∀ x, d x x = x)
    (rect : ∀ x y z w, d (d x y) (d z w) = d x w) (k i j : M) (u x y : S)
    (eq : ∀ n < Fintype.card (M × S) - 1,
      F.run n k u = d (F.run n i x) (F.run n j y)) :
    ∀ n, F.run n k u = d (F.run n i x) (F.run n j y) := by
  have left (n : ℕ) : d (F.run n k u) = d (F.run n i x) := by
    refine (history_equal_iff F.step (fun p => d p.2) (k, u) (i, x)).mpr ?_ n
    intro t ht
    change d (F.run t k u) = d (F.run t i x)
    rw [eq t ht]
    exact funext fun z => by simpa only [diag] using rect (F.run t i x) (F.run t j y) z z
  have right (n : ℕ) : (fun z => d z (F.run n k u)) = (fun z => d z (F.run n j y)) := by
    refine (history_equal_iff F.step (fun p z => d z p.2) (k, u) (j, y)).mpr ?_ n
    intro t ht
    change (fun z => d z (F.run t k u)) = (fun z => d z (F.run t j y))
    rw [eq t ht]
    exact funext fun z => by simpa only [diag] using rect z z (F.run t i x) (F.run t j y)
  intro n
  exact (diag _).symm.trans ((congrFun (left n) _).trans (congrFun (right n) _))

/-- A linear cutoff in the joint state count, independent of the size
of the set of starting conditions allowed for the register. -/
theorem trajectories_split_iff (d : S → S → S) :
    (F.trajectories seeds).Split d ↔
      (F.tracePrefix seeds (Fintype.card (M × S) - 1)).Split d := by
  constructor
  · intro h
    refine ⟨h.diag, h.rect, fun k t => h.preserve k t.val, fun i j => ?_⟩
    obtain ⟨k, eq⟩ := h.merge i j
    exact ⟨k, fun t => eq t.val⟩
  · intro h
    refine ⟨h.diag, h.rect, fun k t x y => ?_, fun i j => ?_⟩
    · exact F.extend_pick d h.diag h.rect k k k (d x y) x y
        (fun n hn => h.preserve k ⟨n, hn⟩ x y) t
    · obtain ⟨k, eq⟩ := h.merge i j
      exact ⟨k, fun t s => F.extend_pick d h.diag h.rect k i j s s s
        (fun n hn => eq ⟨n, hn⟩ s) t⟩

end Embedded.ClosedSystem
end Rati.Physics
