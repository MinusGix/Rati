/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.PartrecCode

/-!
# A primitive recursive binary tree with no computable path

At level `n`, simulate every earlier program on its own index for `n`
steps. A word fails if any returning program has guessed its own bit.
A longer simulation preserves every failure.

To pass a finite horizon, write the opposite of each observed Boolean
output and use a default bit elsewhere. These finite choices are uniform
in the horizon. They need not extend one another. Taking the opposite of
each eventual output gives an infinite path, while a program computing
any such path would eventually be caught on its own index.
-/

@[expose] public section

namespace Rati.LogicalInduction.Compact.Separation

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_mono evaln_sound evaln_complete)

def run (n j : ℕ) := evaln n (ofNat Code j) j

private theorem run_prim : Primrec₂ run :=
  Code.primrec_evaln.comp (Primrec.pair (Primrec.pair .fst ((Primrec.ofNat Code).comp .snd)) .snd)

/-- Test only bits strictly before the current date. -/
def fire (u : ℕ → Bool) (n : ℕ) : Bool :=
  (List.range n).any fun j => decide (run n j = some (encode (u j)))

theorem fire_iff (u : ℕ → Bool) (n : ℕ) :
    fire u n = true ↔ ∃ j < n, encode (u j) ∈ evaln n (ofNat Code j) j := by
  simp only [fire, List.any_eq_true, List.mem_range, run, Option.mem_def]
  exact exists_congr fun _ => and_congr_right fun _ => ⟨of_decide_eq_true, decide_eq_true⟩

variable {u v : ℕ → Bool} {m n : ℕ}

theorem past (same : ∀ j < n, u j = v j) : fire u n = fire v n := by
  rw [Bool.eq_iff_iff, fire_iff, fire_iff]
  exact exists_congr fun j => and_congr_right fun lt => by rw [same j lt]

theorem persists (hit : fire u m = true) (le : m ≤ n) : fire u n = true := by
  obtain ⟨j, lt, out⟩ := (fire_iff _ _).mp hit
  exact (fire_iff _ _).mpr ⟨j, lt.trans_le le, evaln_mono le out⟩

/-- A single program index suffices to catch a computable sequence. -/
theorem eventually_fires (c : Computable u) : ∃ N, ∀ n ≥ N, fire u n = true := by
  obtain ⟨prog, eq⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Computable.encode.comp c))
  let j := encode prog
  have out : encode (u j) ∈ (ofNat Code j).eval j := by
    rw [show ofNat Code j = prog from ofNat_encode _, eq]
    simp
  obtain ⟨N, done⟩ := evaln_complete.mp out
  have hit := (fire_iff u N).mpr ⟨j, Code.evaln_bound done, done⟩
  exact ⟨N, fun _ le => persists hit le⟩

theorem no_computable (c : Computable u) : ∀ N, ∃ n ≥ N, fire u n = true := by
  obtain ⟨M, done⟩ := eventually_fires c
  exact fun N => ⟨max N M, le_max_left .., done _ (le_max_right ..)⟩

/-- The word for horizon `N`, extended by false past its end. -/
def bits (N j : ℕ) : Bool := decide (run N j = some (encode false))

theorem bits_prim : Primrec₂ bits := (Primrec.eq.comp run_prim (.const _)).decide

theorem bits_quiet (N : ℕ) : ∀ n ≤ N, fire (bits N) n = false := by
  intro n le
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨j, _, guess⟩ := (fire_iff _ _).mp hit
  have done : run N j = some (encode (bits N j)) := Option.mem_def.mp (evaln_mono le guess)
  have h : bits N j = true ↔ bits N j = false := by
    conv => lhs; unfold bits
    rw [decide_eq_true_eq, done, Option.some.injEq, encode_injective.eq_iff]
  cases e : bits N j <;> simp [e] at h

theorem finite (N : ℕ) : ∃ u : ℕ → Bool, Primrec u ∧ ∀ n ≤ N, fire u n = false :=
  ⟨bits N, bits_prim.comp (.const N) .id, bits_quiet N⟩

theorem exists_quiet : ∃ u, ∀ n, fire u n = false := by
  classical
  let u (j : ℕ) := decide (encode false ∈ (ofNat Code j).eval j)
  refine ⟨u, fun n => Bool.eq_false_iff.mpr fun h => ?_⟩
  obtain ⟨j, _, guess⟩ := (fire_iff _ _).mp h
  have out := evaln_sound guess
  by_cases e : encode false ∈ (ofNat Code j).eval j
  · have same : u j = false := encode_injective (Part.mem_unique out e)
    exact Bool.eq_false_iff.mp same (decide_eq_true e)
  have eq : u j = false := decide_eq_false e
  rw [eq] at out
  exact e out

/-- A finite word is rejected exactly when the test fires at its length. -/
def check (xs : List Bool) : Bool := fire (fun j => xs.getD j false) xs.length

theorem check_prim : Primrec check := by
  open Primrec in
    exact list_any (list_range.comp list_length) <| Primrec₂.mk <|
      (Primrec.eq.comp (run_prim.comp (list_length.comp fst) snd)
        (option_some.comp (Primrec.encode.comp (list_getD false)))).decide

theorem check_range (u : ℕ → Bool) (n : ℕ) :
    check ((List.range n).map u) = fire u n := by
  unfold check
  rw [List.length_map, List.length_range]
  apply past
  intro j hj
  have lt : j < ((List.range n).map u).length := by simpa
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  simp

theorem check_take (xs : List Bool) (pass : check xs = false) (n : ℕ) :
    check (xs.take n) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq : fire (fun j => (xs.take n).getD j false) (xs.take n).length =
      fire (fun j => xs.getD j false) (xs.take n).length := by
    apply past
    intro j hj
    have lt := hj.trans_le (List.length_take_le' n xs)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem lt, List.getElem_take]
  exact Bool.eq_false_iff.mp pass (persists (eq ▸ h) (List.length_take_le' n xs))

/-- One explicit accepted word at each level. -/
def word (N : ℕ) := (List.range N).map (bits N)

theorem word_prim : Primrec word := Primrec.list_map Primrec.list_range bits_prim

theorem word_length (N : ℕ) : (word N).length = N := by simp [word]

theorem word_quiet (N : ℕ) : check (word N) = false :=
  (check_range _ _).trans (bits_quiet _ _ le_rfl)

theorem fire_prim (c : Primrec u) : Primrec (fire u) :=
  (check_prim.comp (Primrec.list_map (g := fun _ => u) Primrec.list_range (c.comp .snd))).of_eq
    (check_range u)

theorem fire_computable (c : Computable u) : Computable (fire u) := by
  have step : Computable₂ fun (_ : ℕ) (p : ℕ × List Bool) => p.2 ++ [u p.1] :=
    Primrec.list_concat.to_comp.comp (Computable.snd.comp .snd) (c.comp (Computable.fst.comp .snd))
  have build : Computable fun n => (List.range n).map u := by
    refine (Computable.nat_rec .id (.const []) step).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, ← ih]; rfl
  exact (check_prim.to_comp.comp build).of_eq (check_range u)

end Rati.LogicalInduction.Compact.Separation
