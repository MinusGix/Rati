/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchPrediction
import Mathlib.Computability.PartrecCode

/-!
# Effective learning of binary histories

A family can be learned with finitely many mistakes by a total computable
rule on finite strings exactly when a *uniformly* computable list covers
the family. Coverage need not be decidable. The list can contain extra
paths. The proof works with Mathlib's partial-recursion definition of
computability.
-/

namespace Rati.LogicalInduction.Branching.Effective

open Encodable

variable {S : Set Path} {g : List Bool → Bool} {x : Path} {n : ℕ}

/-- The actual finite input in chronological order. -/
def history (x : Path) (n : ℕ) : List Bool := (List.range n).map x

@[simp] theorem length_history (x : Path) (n : ℕ) : (history x n).length = n := by
  simp [history]

theorem get_history (x : Path) {i : ℕ} (hi : i < n) : (history x n)[i]? = some (x i) := by
  rw [history, List.getElem?_map, List.getElem?_range hi, Option.map_some]

theorem history_online : Online history := fun _ _ _ h =>
  List.map_congr_left fun _ hi => h _ (List.mem_range.mp hi)

def drive (g : List Bool → Bool) : Rule Bool := fun x n => g (history x n)

theorem drive_online (g : List Bool → Bool) : Online (drive g) :=
  fun x y n h => congrArg g (history_online x y n h)

def unpack (v : List Bool) : Path := fun i => v.getD i false

theorem unpack_same (x : Path) (n : ℕ) : Same (unpack (history x n)) x n := by
  intro i hi
  rw [unpack, List.getD_eq_getElem?_getD, get_history x hi]
  rfl

/-- A single total program takes a history and outputs a bit. -/
def Predictable (S : Set Path) : Prop :=
  ∃ g : List Bool → Bool, Computable g ∧ ∀ x ∈ S, ∃ d, ∀ n, errors (drive g) x n ≤ d

/-- One total program for the two inputs (index, date). -/
def Covered (S : Set Path) : Prop :=
  ∃ E : ℕ → Path, Computable₂ E ∧ ∀ x ∈ S, ∃ k, E k = x

/-- Reconstruct the state using just the supplied prefix. -/
def learn (E : ℕ → Path) (v : List Bool) : Bool := predict E (unpack v) v.length

theorem learn_drive (E : ℕ → Path) : drive (learn E) = predict E := by
  funext x n
  simp only [drive, learn, length_history]
  exact predict_online E _ _ n (unpack_same x n)

theorem learn_computable {E : ℕ → Path} (h : Computable₂ E) : Computable (learn E) := by
  let step (v : List Bool) (p : ℕ × ℕ) :=
    cond (E p.2 p.1 == unpack v p.1) p.2 (p.2+1)
  have c : Computable₂ step := by
    have read : Computable fun a : List Bool × ℕ × ℕ => unpack a.1 a.2.1 :=
      (Primrec.list_getD false).to_comp.comp .fst (Computable.fst.comp .snd)
    have get : Computable fun a : List Bool × ℕ × ℕ => E a.2.2 a.2.1 :=
      h.comp (Computable.snd.comp .snd) (Computable.fst.comp .snd)
    have test := Primrec.beq.to_comp.comp get read
    exact (Computable.cond test (Computable.snd.comp .snd)
      (Computable.succ.comp (Computable.snd.comp .snd))).of_eq
      fun a => by simp [step]
  have state : Computable fun v : List Bool => index E (unpack v) v.length :=
    Computable.nat_rec .list_length (.const 0) c
  exact h.comp state .list_length

theorem Covered.predictable (h : Covered S) : Predictable S := by
  obtain ⟨E, he, all⟩ := h
  refine ⟨learn E, learn_computable he, fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := all x hx
  rw [learn_drive]
  exact ⟨k, errors_predict E k⟩

/-- From a finite seed continue forever with one's own predictions. -/
def continueFrom (g : List Bool → Bool) (v : List Bool) : Path :=
  rollout (drive g) (unpack v) v.length

theorem continue_eq (g : List Bool → Bool) (v : List Bool) (n : ℕ) :
    continueFrom g v n = v[n]?.getD (g (history (continueFrom g v) n)) := by
  rcases lt_or_ge n v.length with hi | hi
  · have h := rollout_agrees (drive g) (unpack v) v.length n hi
    rw [continueFrom, h, unpack, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [List.getElem?_eq_none hi]
  exact rollout_follows (drive_online g) _ hi

theorem continue_computable (h : Computable g) : Computable₂ (continueFrom g) := by
  let step (v l : List Bool) := some (v[l.length]?.getD (g l))
  have c : Computable₂ step :=
    (Computable.option_some.comp <| Computable.option_getD
      (Computable.list_getElem?.comp .fst (Computable.list_length.comp .snd)) (h.comp .snd))
  refine Computable.nat_strong_rec _ c ?_
  intro v i
  change step v (history (continueFrom g v) i) = _
  unfold step
  rw [length_history, ← continue_eq]

def seed (i : ℕ) : List Bool := (decode i).getD []

theorem seed_computable : Computable seed :=
  Computable.option_getD .decode (.const [])

@[simp] theorem seed_encode (v : List Bool) : seed (encode v) = v := by
  simp [seed, encodek]

/-- Enumerate every finite seed. The successful path occurs among the
continuations, indexed by the prefix after its last mistake. -/
theorem Predictable.covered (h : Predictable S) : Covered S := by
  obtain ⟨g, comp, learnable⟩ := h
  refine ⟨fun i => continueFrom g (seed i),
    (continue_computable comp).comp (seed_computable.comp .fst) .snd, ?_⟩
  intro x hx
  obtain ⟨_, cap⟩ := learnable x hx
  obtain ⟨m, hm⟩ := eventual cap
  refine ⟨encode (history x m), ?_⟩
  simp only [seed_encode, continueFrom, length_history]
  exact (rollout_unique (drive_online g) (unpack_same x m).symm
    (fun i hi => (hm i hi).symm)).symm

theorem predictable_iff : Predictable S ↔ Covered S :=
  ⟨Predictable.covered, Covered.predictable⟩

theorem Covered.pointwise (h : Covered S) (hx : x ∈ S) : Computable x := by
  obtain ⟨E, c, all⟩ := h
  obtain ⟨k, rfl⟩ := all x hx
  exact c.comp (.const k) .id

/-- The collection of all total bit predictors is countable. This is an
existence statement for a list, without computability of its evaluation. -/
theorem predictors_countable : Countable {g : List Bool → Bool // Computable g} := by
  let key (g : {g : List Bool → Bool // Computable g}) : {f : ℕ → ℕ // Computable f} :=
    ⟨fun i => encode (g.val (seed i)), Computable.encode.comp (g.property.comp seed_computable)⟩
  refine Function.Injective.countable (f := key) ?_
  intro p q eq
  apply Subtype.ext
  funext v
  have atv := congrFun (congrArg Subtype.val eq) (encode v)
  apply encode_injective
  simpa [key] using atv

end Rati.LogicalInduction.Branching.Effective
