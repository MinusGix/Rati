/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileReduction

/-!
# Closed witnesses for the existence of a market

Use the prefix topology on sequences of discrete symbols. A closed
condition has a finite witness to failure. An analytic set is the
projection of a closed condition with a stream of natural numbers as
witness. Borel sets are generated from closed sets by complement
and countable union. All constructions use explicit prefix tests.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

variable {α β : Type*} {x y : ℕ → α} {a b : ℕ → ℕ}
  {m n i j : ℕ} {S T : Set (ℕ → α)} {U : ℕ → Set (ℕ → α)}

def Agree (n : ℕ) (x y : ℕ → α) := ∀ j < n, x j = y j

def Closed (S : Set (ℕ → α)) := ∀ x, x ∉ S → ∃ n, ∀ y, Agree n x y → y ∉ S

def ClosedPair (R : (ℕ → α) → (ℕ → ℕ) → Prop) :=
  ∀ x a, ¬ R x a → ∃ n, ∀ y b, Agree n x y → Agree n a b → ¬ R y b

def Analytic (S : Set (ℕ → α)) :=
  ∃ R, ClosedPair R ∧ ∀ x, x ∈ S ↔ ∃ a, R x a

inductive Borel : Set (ℕ → α) → Prop where
  | basic {S : Set (ℕ → α)} : Closed S → Borel S
  | compl {S : Set (ℕ → α)} : Borel S → Borel Sᶜ
  | union {U : ℕ → Set (ℕ → α)} : (∀ i, Borel (U i)) → Borel {x | ∃ i, x ∈ U i}

theorem Agree.refl (n : ℕ) (x : ℕ → α) : Agree n x x := fun _ _ => rfl
theorem Agree.symm (h : Agree n x y) : Agree n y x := fun _ lt => (h _ lt).symm
theorem Agree.mono (h : Agree n x y) (le : m ≤ n) : Agree m x y :=
  fun _ lt => h _ (lt.trans_le le)

theorem Agree.trans {z : ℕ → α} (h : Agree n x y) (h' : Agree n y z) :
    Agree n x z := fun _ lt => (h _ lt).trans (h' _ lt)

theorem agree_of_finite {f : (ℕ → α) → β} (read : Reads f) (x : ℕ → α) :
    ∃ n, ∀ y, Agree n x y → f x = f y := by
  obtain ⟨F, ok⟩ := read x
  exact ⟨F.sup id + 1, fun y eq => ok y fun t ht =>
    eq t (Nat.lt_succ_of_le (le_sup (f := id) ht))⟩

theorem closed_of_reads {f : (ℕ → α) → β} (read : Reads f) (p : β → Prop) :
    Closed {x | p (f x)} := by
  intro x bad
  obtain ⟨n, good⟩ := agree_of_finite read x
  exact ⟨n, fun y eq hit => bad (show p (f x) from (good y eq).symm ▸ (show p (f y) from hit))⟩

theorem Closed.all {ι : Type*} {A : ι → Set (ℕ → α)} (h : ∀ i, Closed (A i)) :
    Closed {x | ∀ i, x ∈ A i} := by
  intro x out
  obtain ⟨i, miss⟩ := not_forall.mp out
  obtain ⟨n, reject⟩ := h i x miss
  exact ⟨n, fun y same ok => reject y same (ok i)⟩

theorem Closed.analytic (h : Closed S) : Analytic S := by
  refine ⟨fun x _ => x ∈ S, fun x _ miss => ?_, fun _ =>
    ⟨fun ok => ⟨fun _ => 0, ok⟩, fun ⟨_, ok⟩ => ok⟩⟩
  obtain ⟨n, bad⟩ := h x miss
  exact ⟨n, fun y _ eq _ => bad y eq⟩

theorem Analytic.pull {f : (ℕ → β) → ℕ → α}
    (h : Analytic S) (read : ∀ i, Reads fun z => f z i) : Analytic {z | f z ∈ S} := by
  obtain ⟨R, closed, law⟩ := h
  refine ⟨fun z a => R (f z) a, fun z a miss => ?_, fun z => law (f z)⟩
  obtain ⟨n, bad⟩ := closed _ _ miss
  obtain ⟨F, ok⟩ := Reads.finite (u := fun i z => f z i) read (range n) z
  refine ⟨max (F.sup id + 1) n, fun w b same eq => bad (f w) b ?_ (eq.mono (le_max_right ..))⟩
  exact fun i lt => ok w (fun j hj => same j
    ((Nat.lt_succ_of_le (le_sup (f := id) hj)).trans_le (le_max_left ..))) i (mem_range.mpr lt)

theorem Analytic.some_mem (h : ∀ i, Analytic (U i)) : Analytic {x | ∃ i, x ∈ U i} := by
  unfold Analytic at h
  choose R closed law using h
  let Q (x : ℕ → α) (a : ℕ → ℕ) := R (a 0) x (fun i => a (i+1))
  refine ⟨Q, fun x a miss => ?_, fun x => ?_⟩
  · obtain ⟨n, bad⟩ := closed (a 0) x _ miss
    refine ⟨n+1, fun y b same eq => ?_⟩
    unfold Q
    rw [← eq 0 (by omega)]
    exact bad y _ (same.mono (Nat.le_succ n)) fun i lt => eq _ (Nat.succ_lt_succ lt)
  constructor
  · rintro ⟨i, ok⟩
    obtain ⟨a, good⟩ := (law i x).mp ok
    exact ⟨fun t => Nat.casesOn (motive := fun _ => ℕ) t i a, good⟩
  rintro ⟨a, good⟩
  exact ⟨a 0, (law _ x).mpr ⟨_, good⟩⟩

theorem Analytic.all (h : ∀ i, Analytic (U i)) : Analytic {x | ∀ i, x ∈ U i} := by
  unfold Analytic at h
  choose R closed law using h
  let Q (x : ℕ → α) (a : ℕ → ℕ) := ∀ i, R i x (fun j => a (Nat.pair i j))
  refine ⟨Q, fun x a miss => ?_, fun x => ?_⟩
  · obtain ⟨i, out⟩ := not_forall.mp miss
    obtain ⟨n, bad⟩ := closed i x _ out
    refine ⟨max n (Nat.pair i n), fun y b same eq ok => bad y _
      (same.mono (le_max_left ..)) ?_ (ok i)⟩
    exact fun j lt => eq _ ((Nat.pair_lt_pair_right i lt).trans_le (le_max_right ..))
  constructor
  · intro ok
    choose a good using fun i => (law i x).mp (ok i)
    refine ⟨fun n => a n.unpair.1 n.unpair.2, fun i => ?_⟩
    simpa only [Nat.unpair_pair] using good i
  rintro ⟨a, ok⟩ i
  exact (law i x).mpr ⟨_, ok i⟩

end Existence

end Rati.LogicalInduction.Compact
