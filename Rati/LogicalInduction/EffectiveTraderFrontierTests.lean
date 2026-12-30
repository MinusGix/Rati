/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderFrontier
import Rati.LogicalInduction.EffectiveTraderBoolean

/-!
# A Boolean market with recognizable exclusions

A candidate world either pays nothing, or it pays a particular named
claim. For any finite assignment we need only inspect the finitely many
named claims and world zero. A stage of the approximation can certify
impossibility. It need never certify its own stabilization.
-/

namespace Rati.LogicalInduction.Universal.Effective.Frontier

open Finset
open scoped Groups.Program

variable {g f : ℕ → ℕ} {T : Trader ℕ ℚ} {A : Set (Trader ℕ ℚ)} {B : Set (ℕ → ℕ)}

open Primrec

theorem binary (w j : ℕ) : payoff w j = 0 ∨ payoff w j = 1 := by
  unfold payoff
  split <;> simp

theorem buy_computable (h : Computable f) : buy f ∈ schedules ℕ :=
  ⟨fun i => [(f i, (i : ℚ))],
    list_cons.to_comp.comp (h.pair natCast_prim.to_comp) (Computable.const []),
    fun i => by simp [buy]⟩

theorem safe_iff (mono : Monotone g) :
    IsLogicalInductorStream (worlds mono) payoff (schedules ℕ) 0 ↔
    ∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n ≥ N, f n < g n :=
  criterion (B := {f | Computable f}) mono (fun _ ht => bounded_names ht)
    (fun _ h => buy_computable h)

abbrev Row := List (ℕ × Bool)

private def candidates (r : Row) := 0 :: r.map fun e => e.1 + 1

private def fitsFrom (k : ℕ) (r : Row) :=
  ∃ w ∈ candidates r, (w = 0 ∨ k < w) ∧
    ∀ e ∈ r, payoff w e.1 = if e.2 then 1 else 0

private theorem fitsFrom_prim : PrimrecRel fitsFrom := by
  have read : PrimrecRel fun e : ℕ × Bool => fun w : ℕ =>
      payoff w e.1 = if e.2 then 1 else 0 :=
    Primrec.eq.comp (payoff_prim.comp snd (fst.comp fst))
      (Primrec.ite (Primrec.eq.comp (snd.comp fst) (const true)) (const 1) (const 0))
  have viable : PrimrecRel fun w : ℕ => fun x : ℕ × Row =>
      (w = 0 ∨ x.1 < w) ∧ ∀ e ∈ x.2, payoff w e.1 = if e.2 then 1 else 0 :=
    PrimrecPred.and (PrimrecPred.or (Primrec.eq.comp fst (const 0))
      (nat_lt.comp (fst.comp snd) fst)) (read.forall_mem_list.comp (snd.comp snd) fst)
  have list : Primrec candidates :=
    list_cons.comp (const 0) (list_map Primrec.id (Primrec.succ.comp (fst.comp snd)))
  exact viable.exists_mem_list.comp (list.comp snd) Primrec.id

private theorem fitsFrom_iff (mono : Monotone g) (n : ℕ) (r : Row) :
    fitsFrom (g n) r ↔ Fits (worlds mono) payoff n r := by
  refine ⟨fun ⟨w, _, live, eq⟩ => ⟨w, live, eq⟩, ?_⟩
  rintro ⟨w, hw, eq⟩
  by_cases mem : w ∈ candidates r
  · exact ⟨w, mem, hw, eq⟩
  refine ⟨0, List.mem_cons_self .., Or.inl rfl, fun e he => ?_⟩
  have ne : w ≠ e.1 + 1 := fun h => mem
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, h.symm⟩))
  rw [← eq e he]
  simp [payoff, ne]

/-- Testing an affirmative singleton detects the cutoff exactly. -/
theorem singleton (mono : Monotone g) (n j : ℕ) :
    Fits (worlds mono) payoff n [(j, true)] ↔ g n ≤ j := by
  constructor
  · rintro ⟨w, mem, hit⟩
    have eq : payoff w j = 1 := hit (j, true) (List.mem_cons_self ..)
    by_cases h : w = j + 1
    · rcases mem with zero | late <;> omega
    simp [payoff, h] at eq
  intro h
  exact ⟨j + 1, Or.inr (Nat.lt_succ_of_le h), by simp [payoff]⟩

private theorem fits_iff (mono : Monotone g) (n : ℕ) (r : Row) :
    Fits (worlds mono) payoff n r ↔
      fitsFrom 0 r ∧ ∀ e ∈ r, e.2 = false ∨ g n ≤ e.1 := by
  rw [← fitsFrom_iff]
  constructor
  · rintro ⟨w, mem, live, eq⟩
    refine ⟨⟨w, mem, live.imp_right (lt_of_le_of_lt (Nat.zero_le _)), eq⟩, ?_⟩
    rintro ⟨j, b⟩ hj
    cases b
    · exact Or.inl rfl
    have yes : payoff w j = 1 := eq _ hj
    by_cases h : w = j + 1
    · exact Or.inr (by dsimp; omega)
    simp [payoff, h] at yes
  rintro ⟨⟨w, mem, _, eq⟩, all⟩
  by_cases live : w = 0 ∨ g n < w
  · exact ⟨w, mem, live, eq⟩
  refine ⟨0, List.mem_cons_self .., Or.inl rfl, ?_⟩
  rintro ⟨j, b⟩ hj
  have atJ := eq _ hj
  have ok : b = false ∨ g n ≤ j := all _ hj
  cases b
  · simp [payoff]
  have ne : w ≠ j + 1 := by simp only [Bool.true_eq_false, false_or] at ok; omega
  simp [payoff, ne] at atJ

private theorem test_prim : Primrec fun x : ℕ × ℕ => (x.1, [(x.2, true)]) :=
  fst.pair (list_cons.comp (snd.pair (const true)) (const []))

theorem winners_iff (mono : Monotone g) :
    Winners (worlds mono) payoff ↔ REPred (fun p : ℕ × ℕ => g p.1 ≤ p.2) := by
  rw [winners_iff_fits (fun w _ => binary w)]
  refine ⟨fun fit => (re_comp fit test_prim.to_comp).of_eq (fun p => singleton mono _ _), ?_⟩
  intro yes
  have one : REPred (fun p : (ℕ × Row) × (ℕ × Bool) => p.2.2 = false ∨ g p.1.1 ≤ p.2.1) :=
    re_either (Primrec.eq.comp (snd.comp snd) (const false)).computablePred.to_re
      (re_comp (f := fun p : (ℕ × Row) × (ℕ × Bool) => (p.1.1, p.2.1)) yes
        (((fst.comp fst).pair (fst.comp snd)).to_comp))
  have base : REPred (fun p : ℕ × Row => fitsFrom 0 p.2) :=
    (fitsFrom_prim.comp (const 0) snd).computablePred.to_re
  exact (re_and base (re_all
    (p := fun (x : ℕ × Row) (e : ℕ × Bool) => e.2 = false ∨ g x.1 ≤ e.1)
    (0, false) Computable.snd one)).of_eq fun p => (fits_iff mono _ _).symm

theorem floors_iff (mono : Monotone g) :
    Floors (worlds mono) payoff ↔ REPred (fun p : ℕ × ℕ => p.2 < g p.1) := by
  rw [floors_iff_exclusions (fun w _ => binary w)]
  refine ⟨fun no => (re_comp no test_prim.to_comp).of_eq
    (fun p => (not_congr (singleton mono _ _)).trans not_le), ?_⟩
  intro no
  have step : REPred (fun p : (ℕ × Row) × (ℕ × Bool) =>
      p.2.2 ≠ false ∧ p.2.1 < g p.1.1) :=
    re_and (Primrec.eq.comp (snd.comp snd) (const false)).not.computablePred.to_re
      (re_comp (f := fun p : (ℕ × Row) × (ℕ × Bool) => (p.1.1, p.2.1)) no
        (((fst.comp fst).pair (fst.comp snd)).to_comp))
  have base : REPred (fun p : ℕ × Row => ¬ fitsFrom 0 p.2) :=
    (fitsFrom_prim.comp (const 0) snd).not.computablePred.to_re
  refine (re_either base (re_some
    (p := fun (x : ℕ × Row) (e : ℕ × Bool) => e.2 ≠ false ∧ e.1 < g x.1)
    Computable.snd step)).of_eq fun p => ?_
  rw [fits_iff, not_and_or]
  push Not
  rfl

theorem one_sided : Floors (worlds barrier_strict.monotone) payoff ∧
    ¬ Winners (worlds barrier_strict.monotone) payoff :=
  ⟨(floors_iff _).mpr barrier_re, fun h => barrier_not_re ((winners_iff _).mp h)⟩

end Rati.LogicalInduction.Universal.Effective.Frontier
