/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Finset.Card

/-!
# A primitive recursive partition against all partial recursive waits

Each row codes a program and a quota. At stage `t` the program gets `t` steps
on the list of previously selected coordinates, newest first. If the answer
is at most `t` and the quota permits, the row takes coordinate `Nat.pair i t`.
Selected coordinates share an even label. Every skip gets a fresh odd label.

The quota bounds the size of each fiber even if the program stalls. If the
program supplies a waiting time at each admissible prefix, the row must fill.
Fiber `a` has at most `a + 1` elements, yet there is no computable bound
on the *last* coordinate of a fiber as a function of its label.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Groups.Challenge

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_complete evaln_mono evaln_sound)

def program (i : ℕ) : Code := ofNat Code i.unpair.1

def ready (i : ℕ) (s : ℕ × List ℕ) : Bool :=
  decide (s.2.length < i.unpair.2) &&
    decide ((evaln s.1 (program i) (encode s.2)).getD (s.1 + 1) ≤ s.1)

def update (i : ℕ) (s : ℕ × List ℕ) : List ℕ :=
  bif ready i s then Nat.pair i s.1 :: s.2 else s.2

def hits (i : ℕ) : ℕ → List ℕ :=
  Nat.rec [] fun t xs => update i (t, xs)

def chosen (i t : ℕ) : Bool := ready i (t, hits i t)

/-- A finite-fiber labeling whose even fibers implement the waiting programs. -/
def label (j : ℕ) : ℕ :=
  bif chosen j.unpair.1 j.unpair.2 then 2 * j.unpair.1 else 2 * j + 1

private theorem ready_prim : Primrec₂ ready := by
  have row : Primrec fun p : ℕ × ℕ × List ℕ => p.1.unpair := Primrec.unpair.comp .fst
  have tick : Primrec fun p : ℕ × ℕ × List ℕ => p.2.1 := Primrec.fst.comp .snd
  have hist : Primrec fun p : ℕ × ℕ × List ℕ => p.2.2 := Primrec.snd.comp .snd
  have sim : Primrec fun p : ℕ × ℕ × List ℕ =>
      evaln p.2.1 (program p.1) (encode p.2.2) :=
    Code.primrec_evaln.comp <| Primrec.pair
      (Primrec.pair tick ((Primrec.ofNat Code).comp (Primrec.fst.comp row)))
      (Primrec.encode.comp hist)
  exact Primrec.and.comp
    (Primrec.nat_lt.comp (Primrec.list_length.comp hist) (Primrec.snd.comp row)).decide
    (Primrec.nat_le.comp (Primrec.option_getD.comp sim (Primrec.succ.comp tick)) tick).decide

theorem label_prim : Primrec label := by
  have step : Primrec₂ update :=
    Primrec.cond (ready_prim.comp .fst .snd) (Primrec.list_cons.comp
      (Primrec₂.natPair.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd))
      (Primrec.snd.comp .snd)
  have run : Primrec₂ hits := Primrec.nat_rec (.const []) step
  have take : Primrec₂ chosen := ready_prim.comp .fst (Primrec.pair .snd (run.comp .fst .snd))
  exact Primrec.cond (take.comp (Primrec.fst.comp .unpair) (Primrec.snd.comp .unpair))
    (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp .unpair))
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))

private theorem chosen_iff (i t : ℕ) : chosen i t = true ↔
    (hits i t).length < i.unpair.2 ∧
      ∃ n ∈ evaln t (program i) (encode (hits i t)), n ≤ t := by
  unfold chosen ready
  dsimp only
  cases evaln t (program i) (encode (hits i t)) <;> simp

private theorem hits_succ (i t : ℕ) : hits i (t + 1) =
    (bif chosen i t then Nat.pair i t :: hits i t else hits i t) := rfl

private theorem label_pair (i t : ℕ) : label (Nat.pair i t) =
    (bif chosen i t then 2 * i else 2 * Nat.pair i t + 1) := by
  simp only [label, Nat.unpair_pair]

private theorem length_le (i t : ℕ) : (hits i t).length ≤ i.unpair.2 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [hits_succ]
    cases pick : chosen i t
    · exact ih
    · exact ((chosen_iff i t).mp pick).1

private theorem stable (i : ℕ) : ∃ T, ∀ t ≥ T, hits i t = hits i T := by
  classical
  let seen (k : ℕ) := ∃ t, (hits i t).length = k
  obtain ⟨T, top⟩ := Nat.findGreatest_spec (P := seen) (length_le i 0) ⟨0, rfl⟩
  refine ⟨T, fun t h => ?_⟩
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    have le := Nat.le_findGreatest (P := seen) (length_le i (t + 1)) ⟨t + 1, rfl⟩
    rw [← top, hits_succ, ih] at le
    rw [hits_succ, ih]
    cases pick : chosen i t <;> simp [pick] at le ⊢

private theorem picked {i t T : ℕ} (pick : chosen i t = true) (lt : t < T) :
    Nat.pair i t ∈ hits i T := by
  induction T, lt using Nat.le_induction with
  | base => simp [hits_succ, pick]
  | succ u _ ih =>
    rw [hits_succ]
    cases chosen i u <;> simp [ih]

private theorem same (i t : ℕ) : ∀ j ∈ hits i t, label j = 2 * i := by
  induction t with
  | zero => simp [hits]
  | succ t ih =>
    rw [hits_succ]
    cases pick : chosen i t
    · exact ih
    · simpa [label_pair, pick] using ih

theorem row_of_even {j i : ℕ} (eq : label j = 2 * i) : j.unpair.1 = i := by
  unfold label at eq
  cases h : chosen j.unpair.1 j.unpair.2 <;> simp [h] at eq <;> omega

theorem slot_of_odd {j i : ℕ} (eq : label j = 2 * i + 1) : j = i := by
  unfold label at eq
  cases h : chosen j.unpair.1 j.unpair.2 <;> simp [h] at eq <;> omega

/-- An even fiber is bounded by the quota stored in its row. -/
theorem fiber_even (i : ℕ) :
    ∃ F : Finset ℕ, (∀ j, j ∈ F ↔ label j = 2 * i) ∧ F.card ≤ i.unpair.2 := by
  obtain ⟨T, frozen⟩ := stable i
  refine ⟨(hits i T).toFinset, fun j => List.mem_toFinset.trans ⟨same i T j, ?_⟩,
    (List.toFinset_card_le _).trans (length_le i T)⟩
  intro eq
  obtain ⟨t, rfl⟩ : ∃ t, j = Nat.pair i t :=
    ⟨j.unpair.2, by rw [← row_of_even eq, Nat.pair_unpair]⟩
  rw [label_pair] at eq
  cases pick : chosen i t
  · simp only [pick, Bool.cond_false] at eq
    omega
  · have mem := picked pick (T := max T (t + 1)) (by omega)
    rwa [frozen _ (le_max_left ..)] at mem

/-- Every fiber has a primitive recursive bound on its cardinality. -/
theorem fiber_bound (a : ℕ) :
    ∃ F : Finset ℕ, (∀ j, j ∈ F ↔ label j = a) ∧ F.card ≤ a + 1 := by
  rcases Nat.even_or_odd a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨F, mem, le⟩ := fiber_even i
    exact ⟨F, by simpa only [two_mul] using mem, (le.trans (Nat.unpair_right_le i)).trans
      (by omega)⟩
  · refine ⟨({i} : Finset ℕ).filter (fun j => label j = 2 * i + 1), fun j => ?_, ?_⟩
    · exact Finset.mem_filter.trans
        ⟨And.right, fun eq => ⟨Finset.mem_singleton.mpr (slot_of_odd eq), eq⟩⟩
    · exact (Finset.card_filter_le ..).trans (by simp)

theorem finite (a : ℕ) : ∃ m, ∀ j, label j = a → j < m := by
  obtain ⟨F, mem, _⟩ := fiber_bound a
  exact ⟨F.sup Nat.succ, fun j h => Finset.le_sup (f := Nat.succ) ((mem j).mpr h)⟩

/-- A program need only halt along the prefixes at which the invariant holds.
The row is fixed before the invariant is supplied. -/
theorem fill (i : ℕ) (Z : List ℕ → Prop) (start : Z [])
    (step : ∀ xs, xs.length < i.unpair.2 → (∀ j ∈ xs, label j = 2 * i) → Z xs →
      ∃ n ∈ (program i).eval (encode xs), ∀ j ≥ n, label j = 2 * i → Z (j :: xs)) :
    ∃ xs, xs.length = i.unpair.2 ∧ (∀ j ∈ xs, label j = 2 * i) ∧ Z xs := by
  have invariant (t : ℕ) : Z (hits i t) := by
    induction t with
    | zero => exact start
    | succ t ih =>
      rw [hits_succ]
      cases pick : chosen i t
      · exact ih
      · obtain ⟨room, x, hx, le⟩ := (chosen_iff i t).mp pick
        obtain ⟨n, hn, next⟩ := step _ room (same i t) ih
        have eq := Part.mem_unique hn (evaln_sound hx)
        exact next _ (eq.le.trans (le.trans (Nat.right_le_pair i t))) (by
          simp [label_pair, pick])
  obtain ⟨T, frozen⟩ := stable i
  refine ⟨hits i T, le_antisymm (length_le i T) ?_, same i T, invariant T⟩
  by_contra! short
  obtain ⟨n, hn, _⟩ := step _ short (same i T) (invariant T)
  obtain ⟨s, hs⟩ := evaln_complete.mp hn
  let t := max T (max n s)
  have fix := frozen t (le_max_left ..)
  have pick : chosen i t = true := by
    rw [chosen_iff, fix]
    exact ⟨short, n, evaln_mono (by omega) hs, by omega⟩
  have h := frozen (t + 1) (by omega)
  rw [hits_succ, pick, fix] at h
  simpa using congrArg List.length h

/-- The label for any prescribed program and quota. -/
theorem realize (c : Code) (r : ℕ) :
    ∃ a, ∀ Z : List ℕ → Prop, Z [] →
      (∀ xs, xs.length < r → (∀ j ∈ xs, label j = a) → Z xs →
        ∃ n ∈ c.eval (encode xs), ∀ j ≥ n, label j = a → Z (j :: xs)) →
      ∃ xs, xs.length = r ∧ (∀ j ∈ xs, label j = a) ∧ Z xs := by
  refine ⟨2 * Nat.pair (encode c) r, ?_⟩
  simpa only [program, Nat.unpair_pair, ofNat_encode] using fill (Nat.pair (encode c) r)

/-- One primitive recursive finite-fiber assignment realizes every prescribed
finite number of successful waits by a partial recursive rule. -/
theorem universal :
    ∃ b : ℕ → ℕ, Primrec b ∧ (∀ a, ∃ m, ∀ j, b j = a → j < m) ∧
      ∀ (c : Code) (r : ℕ), ∃ a, ∀ Z : List ℕ → Prop, Z [] →
        (∀ xs, xs.length < r → (∀ j ∈ xs, b j = a) → Z xs →
          ∃ n ∈ c.eval (encode xs), ∀ j ≥ n, b j = a → Z (j :: xs)) →
        ∃ xs, xs.length = r ∧ (∀ j ∈ xs, b j = a) ∧ Z xs :=
  ⟨label, label_prim, finite, realize⟩

/-- Keeping just the rows of quota two suffices. After the first hit the
program can wait out any proposed computable bound for the same fiber. -/
theorem no_computable_end_of_two {b : ℕ → ℕ}
    (kept : ∀ i, i.unpair.2 = 2 → ∀ j, label j = 2 * i → b j = 2 * i) :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ a j, b j = a → j < f a := by
  rintro ⟨f, comp, bound⟩
  let head (n : ℕ) := (ofNat (List ℕ) n).getD 0 0
  have hd : Primrec head := (Primrec.list_getD 0).comp (Primrec.ofNat _) (.const 0)
  obtain ⟨c, eq⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (comp.comp (label_prim.comp hd).to_comp))
  let i := Nat.pair (encode c) 2
  have quota : i.unpair.2 = 2 := by simp [i]
  have code : program i = c := by simp [program, i]
  let a := 2 * i
  let Z (xs : List ℕ) := xs.length ≤ 1
  have step (xs : List ℕ) (_ : xs.length < 2) (same : ∀ j ∈ xs, label j = a) (_ : Z xs) :
      ∃ n ∈ c.eval (encode xs), ∀ j ≥ n, label j = a → Z (j :: xs) := by
    refine ⟨f (label (head (encode xs))), by rw [eq]; simp, ?_⟩
    intro j late hj
    cases xs with
    | nil => exact le_rfl
    | cons x xs =>
      have first := same x (List.mem_cons_self ..)
      simp only [head, ofNat_encode, List.getD_cons_zero, first] at late
      exact ((bound a j (kept i quota j hj)).not_ge late).elim
  obtain ⟨xs, len, _, short⟩ := fill i Z (Nat.zero_le _) (by rw [quota, code]; exact step)
  rw [quota] at len
  exact (show ¬ 2 ≤ 1 by decide) (len ▸ short : 2 ≤ 1)

/-- Despite the cardinality bound, there is no computable bound on where a
fiber ends. -/
theorem no_computable_end :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ a j, label j = a → j < f a :=
  no_computable_end_of_two fun _ _ _ eq => eq

end Rati.LogicalInduction.Universal.Groups.Challenge
