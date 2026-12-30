/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Total computable bounds on finite tests

A partial procedure defined on every allowed input can be extended to
a total procedure if excluded inputs are recursively enumerable. On
bounded lists, take a finite maximum of the extended procedure.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Groups

open Finset

/-- Race the given calculation against a recognizer for failure of the
promise. The result agrees with the calculation on promised inputs. -/
theorem total_on_promise {α : Type*} [Primcodable α] {p : α → Prop} {f : α →. ℕ}
    (program : Partrec f) (halts : ∀ x, p x → (f x).Dom) (reject : REPred fun x => ¬p x) :
    ∃ h, Computable h ∧ ∀ x, p x → h x ∈ f x := by
  obtain ⟨k, pk, spec⟩ := program.merge' (reject.map (Computable.const 0).to₂)
  have total (x) : (k x).Dom := by
    apply (spec x).2.mpr
    by_cases ok : p x
    · exact Or.inl (halts x ok)
    right
    exact ⟨ok, trivial⟩
  refine ⟨fun x => (k x).get (total x), pk.of_eq_tot (fun x => ⟨total x, rfl⟩), ?_⟩
  intro x ok
  rcases (spec x).1 _ ⟨total x, rfl⟩ with h | h
  · exact h
  simp [Part.mem_map_iff, Part.mem_assert_iff, ok] at h

open Computable in
theorem range_sup_computable {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ}
    (hf : Computable₂ f) (hg : Computable g) :
    Computable fun m => (range (g m)).sup (f m) := by
  let step (m : ℕ) (v : ℕ × ℕ) := max (f m v.1) v.2
  have op : Computable₂ step :=
    Primrec.nat_max.to_comp.comp (hf.comp fst (fst.comp snd)) (snd.comp snd)
  refine (nat_rec hg (const 0) op).of_eq ?_
  intro m
  induction g m with
  | zero => simp
  | succ k ih => simp [range_add_one, sup_insert, step, ih]

private def extend (m : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  [] :: (List.range m).flatMap fun j => L.map (List.cons j)

private def catalog (m : ℕ) : List (List ℕ) :=
  (extend m)^[m] [[]]

open Primrec in
private theorem catalog_prim : Primrec catalog := by
  have children : Primrec₂ fun p : ℕ × List (List ℕ) => fun j : ℕ => p.2.map (List.cons j) :=
    list_map (snd.comp fst) (list_cons.comp (snd.comp fst) snd).to₂
  have op : Primrec₂ extend :=
    list_cons.comp (const []) (list_flatMap (list_range.comp fst) children)
  exact nat_iterate Primrec.id (const [[]]) op

private theorem mem_catalog {m : ℕ} {xs : List ℕ} (len : xs.length ≤ m)
    (small : ∀ j ∈ xs, j < m) : xs ∈ catalog m := by
  suffices ∀ n, ∀ ys : List ℕ, ys.length ≤ n → (∀ j ∈ ys, j < m) → ys ∈ (extend m)^[n] [[]] from
    this m xs len small
  intro n
  induction n with
  | zero =>
    intro ys h _
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
    simp
  | succ n ih =>
    intro ys h bound
    rw [Function.iterate_succ_apply']
    cases ys with
    | nil => exact List.mem_cons_self
    | cons j zs =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (bound j (by simp)), ?_⟩
      exact List.mem_map.mpr ⟨zs, ih zs (Nat.le_of_succ_le_succ h)
        (fun k hk => bound k (List.mem_cons_of_mem _ hk)), rfl⟩

/-- Bound all tests of length at most m with entries below m, including
repetitions, arbitrary order and the empty list. -/
theorem computable_list_bound {f : List ℕ → ℕ} (hf : Computable f) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ m (xs : List ℕ), xs.length ≤ m →
      (∀ j ∈ xs, j < m) → f xs ≤ g m := by
  have cost : Computable₂ fun m i => f ((catalog m).getD i []) :=
    hf.comp ((Primrec.list_getD []).to_comp.comp
      (catalog_prim.to_comp.comp Computable.fst) Computable.snd)
  refine ⟨_, range_sup_computable cost (Computable.list_length.comp catalog_prim.to_comp), ?_⟩
  intro m xs len small
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (mem_catalog len small)
  refine le_trans ?_ (le_sup (f := fun j => f ((catalog m).getD j [])) (mem_range.mpr hi))
  simp [List.getD, hi]

end Rati.LogicalInduction.Universal.Groups
