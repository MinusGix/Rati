/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Reading an infinitely branching tree from binary observations

View a bit stream as rows indexed by natural numbers. The first marked
column in a row fixes its value permanently. Test `i` fires until all
of the first `i` rows have a value and the resulting list is accepted. No
prefix closure or decidability assumption is needed for the equivalence.
-/

@[expose] public section

namespace Rati.LogicalInduction.Compact.Branch

open Finset

variable {u v : ℕ → Bool} {a : ℕ → ℕ} {i j k m n : ℕ} {ok : List ℕ → Prop}

/-- The only mark in row `j` is at column `a j`. -/
def encode (a : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (n.unpair.2 = a n.unpair.1)

/-- Decode row `j` using just the observations strictly before `n`. -/
def decode (u : ℕ → Bool) (j : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match decode u j n with
    | some k => some k
    | none => if n.unpair.1 = j ∧ u n then some n.unpair.2 else none

theorem decode_past (j : ℕ) (same : ∀ r < n, u r = v r) :
    decode u j n = decode v j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [decode, decode, ih (fun _ lt => same _ (Nat.lt_succ_of_lt lt)), same n (Nat.lt_succ_self n)]

theorem stable (read : decode u j n = some k) (late : n ≤ m) :
    decode u j m = some k := by
  induction m, late using Nat.le_induction with
  | base => exact read
  | succ m _ ih => rw [decode, ih]

theorem unique {l : ℕ} (first : decode u j n = some k) (second : decode u j m = some l) :
    k = l :=
  Option.some.inj ((stable first (le_max_left n m)).symm.trans (stable second (le_max_right n m)))

theorem decode_encode (a : ℕ → ℕ) (j n : ℕ) :
    decode (encode a) j n = if Nat.pair j (a j) < n then some (a j) else none := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    have here : (n.unpair.1 = j ∧ encode a n) ↔ Nat.pair j (a j) = n := by
      simp only [encode, decide_eq_true_eq]
      constructor
      · rintro ⟨eq, hit⟩
        rw [← eq, ← hit, Nat.pair_unpair]
      rintro rfl
      simp
    rw [decode, ih]
    rcases lt_trichotomy (Nat.pair j (a j)) n with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h]
    · simp [encode]
    simp [here, h.not_gt, Nat.not_lt.mpr h, h.ne']

/-- The executable test only requires a Boolean predicate on finite lists. -/
def test (accept : List ℕ → Bool) (i : ℕ) (u : ℕ → Bool) (n : ℕ) : Bool :=
  if ∀ j : Fin i, decode u j n ≠ none then
    !(accept (List.ofFn fun j : Fin i => (decode u j n).getD 0))
  else true

open Classical in
noncomputable def fire (ok : List ℕ → Prop) (i : ℕ) (u : ℕ → Bool) (n : ℕ) : Bool :=
  test (fun xs => decide (ok xs)) i u n

theorem fire_test (accept : List ℕ → Bool) :
    fire (fun xs => accept xs = true) = test accept := by
  funext i u n
  unfold fire
  refine congrArg (fun b => test b i u n) ?_
  funext xs
  simp

theorem test_past (accept : List ℕ → Bool) (i : ℕ) (same : ∀ j < n, u j = v j) :
    test accept i u n = test accept i v n := by
  simp only [test, fun j => decode_past j same]

theorem past (ok : List ℕ → Prop) (i : ℕ) (same : ∀ j < n, u j = v j) :
    fire ok i u n = fire ok i v n :=
  test_past _ i same

theorem quiet_iff :
    fire ok i u n = false ↔
      ∃ b : Fin i → ℕ, (∀ j : Fin i, decode u j n = some (b j)) ∧ ok (List.ofFn b) := by
  unfold fire test
  split
  next ready =>
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    have read (j : Fin i) :
        decode u j n = some ((decode u j n).getD 0) := by
      cases eq : decode u j n with
      | none => exact (ready j eq).elim
      | some _ => rfl
    constructor
    · exact fun yes => ⟨_, read, yes⟩
    rintro ⟨b, eq, yes⟩
    simpa only [eq, Option.getD_some] using yes
  next fail =>
    simp only [Bool.true_eq_false, false_iff]
    rintro ⟨b, eq, _⟩
    exact fail fun j => by simp [eq]

/-- A test which has stopped firing never fires again. -/
theorem quiet_later (quiet : fire ok i u n = false) (late : n ≤ m) : fire ok i u m = false := by
  obtain ⟨b, read, yes⟩ := quiet_iff.mp quiet
  exact quiet_iff.mpr ⟨b, fun j => stable (read j) late, yes⟩

def Decodes (u : ℕ → Bool) (a : ℕ → ℕ) : Prop :=
  ∀ j, ∃ n, decode u j n = some (a j)

theorem decodes_encode (a : ℕ → ℕ) : Decodes (encode a) a :=
  fun j => ⟨Nat.pair j (a j) + 1, by simp [decode_encode]⟩

theorem Decodes.eventually_iff (h : Decodes u a) (ok : List ℕ → Prop) (i : ℕ) :
    (∃ N, ∀ n ≥ N, fire ok i u n = false) ↔
      ok (List.ofFn (fun j : Fin i => a j.val)) := by
  constructor
  · rintro ⟨n, quiet⟩
    obtain ⟨b, read, yes⟩ := quiet_iff.mp (quiet n le_rfl)
    have same : b = fun j : Fin i => a j.val := by
      funext j
      obtain ⟨_, eq⟩ := h j
      exact unique (read j) eq
    exact same ▸ yes
  intro yes
  choose t done using h
  refine ⟨univ.sup (fun j : Fin i => t j), fun n late => ?_⟩
  exact quiet_iff.mpr ⟨fun j : Fin i => a j.val, fun (j : Fin i) => stable (done j)
    ((le_sup (f := fun j : Fin i => t j) (mem_univ j)).trans late), yes⟩

theorem iff_decodes (ok : List ℕ → Prop) (u : ℕ → Bool) :
    (∀ i, ∃ N, ∀ n ≥ N, fire ok i u n = false) ↔
      ∃ a : ℕ → ℕ, Decodes u a ∧ ∀ n, ok (List.ofFn (fun i : Fin n => a i.val)) := by
  constructor
  · intro quiet
    have read (j : ℕ) : ∃ k n, decode u j n = some k := by
      obtain ⟨n, endTest⟩ := quiet (j + 1)
      obtain ⟨b, done, _⟩ := quiet_iff.mp (endTest n le_rfl)
      exact ⟨_, n, done ⟨j, Nat.lt_succ_self j⟩⟩
    choose a ha using read
    exact ⟨a, ha, fun i => (Decodes.eventually_iff ha ok i).mp (quiet i)⟩
  rintro ⟨a, read, good⟩ i
  exact (read.eventually_iff ok i).mpr (good i)

theorem iff_branch (ok : List ℕ → Prop) :
    (∃ u : ℕ → Bool, ∀ i, ∃ N, ∀ n ≥ N, fire ok i u n = false) ↔
      ∃ a : ℕ → ℕ, ∀ n, ok (List.ofFn (fun i : Fin n => a i.val)) := by
  constructor
  · rintro ⟨u, quiet⟩
    obtain ⟨a, _, yes⟩ := (iff_decodes ok u).mp quiet
    exact ⟨a, yes⟩
  rintro ⟨a, good⟩
  exact ⟨encode a, (iff_decodes ok _).mpr ⟨a, decodes_encode a, good⟩⟩

/-- Failure of a single eventual test means that it fires on every date. -/
theorem forever_iff :
    (∀ n, fire ok i u n = true) ↔ ¬ ∃ N, ∀ n ≥ N, fire ok i u n = false := by
  constructor
  · rintro all ⟨n, quiet⟩
    simpa [all n] using quiet n le_rfl
  intro fail n
  exact Bool.eq_true_of_not_eq_false fun quiet => fail ⟨n, fun _ late => quiet_later quiet late⟩

theorem no_branch (ok : List ℕ → Prop) :
    (∀ u : ℕ → Bool, ∃ i, ∀ n, fire ok i u n = true) ↔
      ¬ ∃ a : ℕ → ℕ, ∀ n, ok (List.ofFn (fun i : Fin n => a i.val)) := by
  simp only [← iff_branch, forever_iff, not_exists, not_forall]

end Rati.LogicalInduction.Compact.Branch
