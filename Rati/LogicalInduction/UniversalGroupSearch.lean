/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Basic

/-!
# Searching for a successful finite test

List all subsets of a finite input. A search through triples of
naturals can return its second component as soon as a primitive
recursive test accepts. Nothing needs to be decided on inputs with
no successful triple.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program

open Finset
open Nat.Partrec (Code)
open Encodable (encode)
open Primrec

/-- The finite trials on a list. Repetitions are harmless. -/
def subsets (xs : List ℕ) : List (List ℕ) :=
  xs.foldr (fun j L => L ++ L.map (j :: ·)) [[]]

theorem subsets_prim : Primrec subsets := by
  have next : Primrec₂ fun (_ : List ℕ) (s : ℕ × List (List ℕ)) =>
      s.2 ++ s.2.map (s.1 :: ·) :=
    list_append.comp (snd.comp snd) (list_map (snd.comp snd)
      (list_cons.comp (fst.comp (snd.comp fst)) snd))
  exact list_foldr .id (const [[]]) next

theorem subset_of_mem {xs ys : List ℕ} (h : ys ∈ subsets xs) :
    ys.toFinset ⊆ xs.toFinset := by
  induction xs generalizing ys with
  | nil =>
    simp [subsets] at h
    simp [h]
  | cons x xs ih =>
    change ys ∈ subsets xs ++ (subsets xs).map (x :: ·) at h
    rw [List.toFinset_cons]
    rcases List.mem_append.mp h with done | next
    · exact (ih done).trans (subset_insert ..)
    obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp next
    rw [List.toFinset_cons]
    exact insert_subset_insert _ (ih hz)

theorem mem_of_subset {xs : List ℕ} {F : Finset ℕ} (h : F ⊆ xs.toFinset) :
    ∃ ys ∈ subsets xs, ys.toFinset = F := by
  induction xs generalizing F with
  | nil =>
    have empty : F = ∅ := by simpa using h
    exact ⟨[], by simp [subsets], by simp [empty]⟩
  | cons x xs ih =>
    rw [List.toFinset_cons] at h
    change ∃ ys ∈ subsets xs ++ (subsets xs).map (x :: ·), ys.toFinset = F
    by_cases mem : x ∈ F
    · have sub : F.erase x ⊆ xs.toFinset := by
        intro y hy
        obtain ⟨ne, inside⟩ := mem_erase.mp hy
        exact (mem_insert.mp (h inside)).resolve_left ne
      obtain ⟨ys, ok, eq⟩ := ih sub
      exact ⟨x :: ys, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨ys, ok, rfl⟩)),
        by rw [List.toFinset_cons, eq, insert_erase mem]⟩
    have sub : F ⊆ xs.toFinset := fun y hy =>
      (mem_insert.mp (h hy)).resolve_left fun eq => mem (eq ▸ hy)
    obtain ⟨ys, ok, eq⟩ := ih sub
    exact ⟨ys, List.mem_append.mpr (Or.inl ok), eq⟩

abbrev Attempt := ℕ × ℕ × ℕ

open Denumerable in
theorem search {p : List ℕ → Attempt → Prop} (pr : PrimrecRel p) :
    ∃ c : Code, ∀ xs : List ℕ, (∃ d, p xs d) →
      ∃ n ∈ c.eval (encode xs), ∃ i t, p xs (i, n, t) := by
  classical
  let test (xs : List ℕ) (k : ℕ) :=
    let d := ofNat Attempt k
    if p xs d then some d.2.1 else none
  have prt : Primrec₂ test :=
    Primrec.ite (pr.comp fst ((Primrec.ofNat Attempt).comp snd))
      (option_some.comp (fst.comp (snd.comp ((Primrec.ofNat Attempt).comp snd)))) (const none)
  have find : Partrec fun xs => Nat.rfindOpt (test xs) :=
    Partrec.rfindOpt (Primrec.to_comp prt)
  obtain ⟨c, spec⟩ := Code.exists_code.mp find
  refine ⟨c, ?_⟩
  rintro xs ⟨d, hd⟩
  have found : (Nat.rfindOpt (test xs)).Dom := Nat.rfindOpt_dom.mpr
    ⟨encode d, d.2.1, by unfold test; rw [ofNat_encode]; simp [hd]⟩
  obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp found
  refine ⟨n, ?_, ?_⟩
  · simpa [spec] using hn
  obtain ⟨k, hit⟩ := Nat.rfindOpt_spec hn
  unfold test at hit
  generalize eq : ofNat Attempt k = e at hit
  dsimp only at hit
  split at hit
  · next ok =>
    have h : e.2.1 = n := Option.some.inj hit
    exact ⟨e.1, e.2.2, h ▸ ok⟩
  contradiction

end Rati.LogicalInduction.Universal.Groups.Program
