/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlHistories

/-!
# What is the effective local memory of a closed computation?

Test the response of the local register to arbitrary finite sequences of
surroundings. This experiment concerns the transition law. It does not grant
the embedded circuit any power to reset or read its surroundings. Identify
two register values if all these experiments give the same external outputs.
The result is a canonical minimal realization, with the original state
transition of the surroundings preserved at every tick.
-/

@[expose] public section

namespace Rati.Physics.Embedded

namespace ControlFamily

variable {S K L T : Type} {R : ControlFamily S K T} {U : ControlFamily S L T}

/-- Redundant names for choices have no influence on valid splits. -/
theorem split_iff_of_surjective (q : K → L) (onto : Function.Surjective q)
    (same : ∀ k, R.run k = U.run (q k)) (d : S → S → S) : R.Split d ↔ U.Split d := by
  constructor
  · intro h
    refine ⟨h.diag, h.rect, ?_, ?_⟩
    · intro i
      obtain ⟨k, rfl⟩ := onto i
      rw [← same]
      exact h.preserve k
    · intro i j
      obtain ⟨a, rfl⟩ := onto i
      obtain ⟨b, rfl⟩ := onto j
      obtain ⟨k, ok⟩ := h.merge a b
      exact ⟨q k, by rw [← same, ← same, ← same]; exact ok⟩
  · intro h
    refine ⟨h.diag, h.rect, fun k => by rw [same]; exact h.preserve (q k), fun a b => ?_⟩
    obtain ⟨i, ok⟩ := h.merge (q a) (q b)
    obtain ⟨k, rfl⟩ := onto i
    exact ⟨k, by rw [same, same, same]; exact ok⟩

end ControlFamily

namespace ClosedSystem

variable {M S K : Type} (F : ClosedSystem M S)

/-- The experimenter supplies the surroundings before each tick. -/
def update (m : M) (s : S) := F.signal s m

def after (m : M) (w : List S) := w.foldl F.update m

/-- Inspect the external output on the last tick of a nonempty input word. -/
def last : M → S → List S → S
  | m, x, [] => F.act x m
  | m, x, y :: w => last (F.update m x) y w

/-- One hole in a sequence of inputs. The two lists fix all surroundings
before and after it. Every input position can be varied in this way. -/
def probes : ControlFamily S M (List S × List S) :=
  ⟨fun m t x => F.last (F.after m t.1) x t.2⟩

theorem last_append (m : M) (x : S) (w : List S) (y : S) (u : List S) :
    F.last m x (w ++ y :: u) = F.last (F.after (F.update m x) w) y u := by
  induction w generalizing m x with
  | nil => rfl
  | cons z w ih => exact ih (F.update m x) z

/-- Move the hole to the very first tick. -/
theorem shift (m : M) (x : S) (t : List S × List S) (y : S) :
    F.probes.run (F.update m x) t y = F.probes.run m ([], t.1 ++ y :: t.2) x :=
  (F.last_append m x t.1 y t.2).symm

/-- For comparing register values only, the final position suffices. -/
theorem probes_eq_iff (m n : M) :
    F.probes.run m = F.probes.run n ↔ ∀ w x, F.act x (F.after m w) = F.act x (F.after n w) := by
  refine ⟨fun eq w x => congrFun (congrFun eq (w, [])) x, fun ok => ?_⟩
  funext t x
  obtain ⟨p, q⟩ := t
  induction q generalizing p x with
  | nil => exact ok p x
  | cons y q ih =>
    have step (a : M) : F.after a (p ++ [x]) = F.update (F.after a p) x := by
      simp [after]
    specialize ih y (p ++ [x])
    simp only [probes, step] at ih
    exact ih

theorem probes_eq_iff_bounded [Fintype M] (m n : M) :
    F.probes.run m = F.probes.run n ↔ ∀ w : List S, w.length < Fintype.card M - 1 →
      ∀ x, F.act x (F.after m w) = F.act x (F.after n w) := by
  rw [probes_eq_iff]
  simpa only [after, funext_iff] using
    fold_equal_iff F.update (fun k s => F.act s k) m n

/-- No two distinct local memories are behaviorally redundant. -/
def Observable : Prop := Function.Injective F.probes.run

/-- The canonical memory retains precisely the full external responses. -/
def Memory := Quotient (Setoid.ker F.probes.run)

def remember (m : M) : F.Memory := Quotient.mk _ m

theorem remember_surjective : Function.Surjective F.remember := Quotient.mk_surjective

theorem remember_eq (m n : M) : F.remember m = F.remember n ↔ F.probes.run m = F.probes.run n :=
  Quotient.eq

/-- A quotient of the local register alone. No identification of states
of the surroundings or change of clock is involved. -/
structure Reduction (G : ClosedSystem K S) (q : M → K) : Prop where
  onto : Function.Surjective q
  update : ∀ m x, q (F.update m x) = G.update (q m) x
  act : ∀ m x, F.act x m = G.act x (q m)

theorem congr_update {m n : M} (eq : F.probes.run m = F.probes.run n) (x : S) :
    F.probes.run (F.update m x) = F.probes.run (F.update n x) := by
  funext t y
  rw [F.shift, F.shift, eq]

def reduced : ClosedSystem F.Memory S where
  step z := Quotient.lift (fun m => (F.remember (F.update m z.2), F.act z.2 m))
    (fun m n eq => Prod.ext ((F.remember_eq _ _).mpr (F.congr_update eq z.2))
      ((F.probes_eq_iff m n).mp eq [] z.2)) z.1

theorem reduces : F.Reduction F.reduced F.remember :=
  ⟨F.remember_surjective, fun _ _ => rfl, fun _ _ => rfl⟩

namespace Reduction

variable {F} {G : ClosedSystem K S} {q : M → K} (h : F.Reduction G q)
include h

theorem after_eq (m : M) (w : List S) : q (F.after m w) = G.after (q m) w := by
  induction w generalizing m with
  | nil => rfl
  | cons s w ih =>
    change q (F.after (F.update m s) w) = G.after (G.update (q m) s) w
    rw [ih, h.update]

theorem last_eq (m : M) (x : S) (w : List S) : F.last m x w = G.last (q m) x w := by
  induction w generalizing m x with
  | nil => exact h.act m x
  | cons s w ih => rw [last, last, ih, h.update]

theorem probes (m : M) : F.probes.run m = G.probes.run (q m) := by
  funext t x
  change F.last _ _ _ = G.last _ _ _
  rw [h.last_eq, h.after_eq]

theorem run (m : M) (n : ℕ) : F.run n m = G.run n (q m) := by
  funext s
  induction n generalizing m s with
  | zero => rfl
  | succ n ih =>
    change F.run n (F.update m s) (F.act s m) = G.run n (G.update (q m) s) (G.act s (q m))
    rw [ih, h.act, h.update]

theorem probe_split (d : S → S → S) : F.probes.Split d ↔ G.probes.Split d :=
  ControlFamily.split_iff_of_surjective q h.onto h.probes d

theorem trajectory_split (d : S → S → S) :
    (F.trajectories Set.univ).Split d ↔ (G.trajectories Set.univ).Split d := by
  let p : ↥(Set.univ : Set M) → ↥(Set.univ : Set K) := fun m => ⟨q m.val, trivial⟩
  apply ControlFamily.split_iff_of_surjective p
  · rintro ⟨k, _⟩
    obtain ⟨m, rfl⟩ := h.onto k
    exact ⟨⟨m, trivial⟩, rfl⟩
  · exact fun m => funext fun n => h.run m.val n

/-- Every reduction maps uniquely onto the canonical memory. -/
theorem minimal : ∃! r : K → F.Memory, G.Reduction F.reduced r ∧ r ∘ q = F.remember := by
  choose u eq using h.onto
  let r (k : K) := F.remember (u k)
  have proj (m) : r (q m) = F.remember m := by
    apply (F.remember_eq _ _).mpr
    rw [h.probes, h.probes m, eq]
  refine ⟨r, ⟨⟨?_, ?_, ?_⟩, funext proj⟩, ?_⟩
  · intro x
    obtain ⟨m, rfl⟩ := F.remember_surjective x
    exact ⟨_, proj m⟩
  · intro k s
    obtain ⟨m, rfl⟩ := h.onto k
    rw [← h.update, proj, proj]
    rfl
  · intro k s
    obtain ⟨m, rfl⟩ := h.onto k
    rw [← h.act, proj]
    rfl
  · intro t ht
    funext k
    obtain ⟨m, rfl⟩ := h.onto k
    exact (congrFun ht.2 m).trans (proj m).symm

end Reduction

theorem reduced_observable : F.reduced.Observable := by
  intro i j eq
  obtain ⟨m, rfl⟩ := F.remember_surjective i
  obtain ⟨n, rfl⟩ := F.remember_surjective j
  rw [← F.reduces.probes, ← F.reduces.probes] at eq
  exact (F.remember_eq _ _).mpr eq

end ClosedSystem
end Rati.Physics.Embedded
