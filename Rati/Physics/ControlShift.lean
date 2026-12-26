/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlDriverMenu

/-!
# A writable transition table

The environment is a single symbol. A register of n symbols stores an
arbitrary transition law for it. An edit shifts in one symbol. After
release, the environment follows the stored law forever. Knowing the
code of the requested law gives an optimal program even for many requests:
every successful preparation must end with exactly this code.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Shift

variable {n : ℕ} {Q K : Type}

abbrev State (n : ℕ) := (Fin n → Fin n) × Fin n

def store (w : List (Fin n)) (size : w.length = n) (i : Fin n) : Fin n :=
  w[i.val]'(by rw [size]; exact i.isLt)

private theorem stored (w : List (Fin n)) (size : w.length = n) :
    List.ofFn (store w size) = w := by
  apply List.ext_getElem (by rw [List.length_ofFn, size])
  intro i h _
  rw [List.getElem_ofFn]
  rfl

def edits (n : ℕ) : EditAction (State n) (Fin n) where
  move x a := (store ((List.ofFn x.1 ++ [a]).drop 1) (by simp), x.2)

def step (x : State n) : State n := (x.1, x.1 x.2)

@[simp] theorem fixed (w : List (Fin n)) (x : State n) :
    ((edits n).execute w x).2 = x.2 := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih ((edits n).move x a)

theorem content (w : List (Fin n)) (x : State n) :
    List.ofFn ((edits n).execute w x).1 = (List.ofFn x.1 ++ w).drop w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [execute]
  | append_singleton w a ih =>
    rw [execute_append]
    change List.ofFn (store ((List.ofFn ((edits n).execute w x).1 ++ [a]).drop 1)
      (by simp)) = _
    rw [stored, ih]
    have le : w.length ≤ (List.ofFn x.1 ++ w).length := by simp
    rw [← List.drop_append_of_le_length le, List.drop_drop, List.append_assoc]
    simp

theorem write (f : Fin n → Fin n) (x : State n) :
    (edits n).execute (List.ofFn f) x = (f, x.2) := by
  refine Prod.ext (List.ofFn_injective ?_) (fixed _ _)
  rw [content, show (List.ofFn f).length = (List.ofFn x.1).length by simp, List.drop_left]

theorem same (x y : State n) : (edits n).env x = (edits n).env y ↔ x.2 = y.2 := by
  constructor
  · obtain ⟨g, eq, _⟩ := ((edits n).invariant_iff Prod.snd).mp (fun _ _ => rfl)
    exact fun h => (congrFun eq x).symm.trans ((congrArg g h).trans (congrFun eq y))
  · intro eq
    rw [← (edits n).env_execute (List.ofFn y.1) x, write, eq]

def layout (n : ℕ) : (edits n).Register (Fin n → Fin n) :=
  (edits n).registerOf Prod.fst Prod.snd Function.bijective_id same
    (fun _ _ eq a =>
      congrArg (fun g : Fin n → Fin n => store ((List.ofFn g ++ [a]).drop 1) (by simp)) eq)

theorem canonical (n : ℕ) [Nonempty (Fin n)] : (edits n).Canonical := by
  refine ((edits n).canonical_iff_faithful
    (fun x => ((layout n).ready_iff x).mpr ?_)).mpr (layout n).faithful
  exact ⟨List.ofFn x.1, fun y => by rw [write]; rfl⟩

theorem follows (f : Fin n → Fin n) (s : Fin n) (t : ℕ) :
    history step (f, s) t = (f, history f s t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [history_succ, ih, history_succ]; rfl

theorem realizes_iff [Nontrivial (Fin n)] (w : List (Fin n)) (f : Fin n → Fin n) :
    (edits n).Realizes step Prod.snd f w ↔ List.ofFn f <:+ w := by
  constructor
  · intro works
    have forced (g : Fin n → Fin n) :
        (List.ofFn g ++ w).drop w.length = List.ofFn f := by
      obtain ⟨s⟩ := (inferInstance : Nonempty (Fin n))
      rw [← content w (g, s)]
      apply congrArg List.ofFn
      funext i
      have eq : ((edits n).execute w (g, s)).1 = ((edits n).execute w (g, i)).1 :=
        List.ofFn_injective (by rw [content, content])
      rw [eq]
      have h := works (g, i) 1
      change ((edits n).execute w (g, i)).1 ((edits n).execute w (g, i)).2 = f i at h
      rwa [fixed] at h
    have long : n ≤ w.length := by
      by_contra! short
      obtain ⟨x, y, ne⟩ := exists_pair_ne (Fin n)
      have diff := (forced (fun _ => x)).trans (forced (fun _ => y)).symm
      obtain ⟨m, len⟩ : ∃ m, n - w.length = m + 1 := ⟨n - w.length - 1, by omega⟩
      simp only [List.ofFn_const, List.drop_append, List.drop_replicate, len,
        List.replicate_succ, List.cons_append, List.cons.injEq] at diff
      exact ne diff.1
    rw [← forced id, List.drop_append, List.drop_eq_nil_of_le (by simpa using long),
      List.nil_append]
    exact List.drop_suffix _ _
  · rintro ⟨p, rfl⟩ x t
    rw [execute_append, write, fixed, follows]

/-- Even a controller allowed to use longer programs must pay for every
suffix of the exact row encodings. -/
theorem installed_iff [Nontrivial (Fin n)] (f : Q → Fin n → Fin n) (K : Type) :
    (edits n).Installed step Prod.snd f K ↔
      Nonempty (Driver.pool (fun q => List.ofFn (f q)) ↪ K) := by
  rw [EditAction.installed_iff]
  constructor
  · rintro ⟨words, ok, ⟨code⟩⟩
    refine ⟨(Set.embeddingOfSubset _ _ ?_).trans code⟩
    rintro u ⟨q, sub⟩
    exact ⟨q, sub.trans ((realizes_iff _ _).mp (ok q))⟩
  · exact fun room =>
      ⟨_, fun _ => (realizes_iff _ _).mpr List.suffix_rfl, room⟩

end Rati.Physics.EditAction.Shift
