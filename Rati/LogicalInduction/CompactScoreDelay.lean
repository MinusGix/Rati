/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScorePartition
import Rati.LogicalInduction.CompactScoreTiming
import Mathlib.Computability.PartrecCode

/-!
# Primitive recursive scores with no computable choice of positive weights

Give each row an initial one, its own program and input. Once it learns
a number K it records exactly K consecutive ones on its private
clock and then stops forever. Every row thus has bounded cost even
on the all-one input. The timing can defeat every computable
attempt to give all rows positive coefficients.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_mono evaln_bound)
open scoped Groups.Program

namespace Delay

variable {i j k n t m : ℕ} {a : ℕ → ℚ}

def run (i k : ℕ) := evaln k (ofNat Code i.unpair.1) i

def pulse (i k : ℕ) : ℚ :=
  if k = 0 ∨ (run i k).isSome ∧ run i (k - (run i k).getD 0) = none then 1 else 0

def weights (i t : ℕ) : ℚ := if i = t.unpair.1 then pulse i t.unpair.2 else 0

open Primrec in
theorem run_prim : Primrec₂ run :=
  Code.primrec_evaln.comp (((Primrec.snd.pair
    ((Primrec.ofNat Code).comp (fst.comp (unpair.comp fst))))).pair fst)

open Primrec in
theorem pulse_prim : Primrec₂ pulse := by
  have shift := nat_sub.comp Primrec.snd (option_getD.comp run_prim (const 0))
  exact Primrec.ite ((Primrec.eq.comp snd (const 0)).or
    ((Primrec.eq.comp (option_isSome.comp run_prim) (const true)).and
      (Primrec.eq.comp (run_prim.comp fst shift) (const none)))) (const 1) (const 0)

open Primrec in
theorem weights_prim : Primrec₂ weights :=
  Primrec.ite (Primrec.eq.comp fst (fst.comp (unpair.comp snd)))
    (pulse_prim.comp fst (snd.comp (unpair.comp snd))) (const 0)

theorem valid : Weights weights := by
  intro i t
  unfold weights pulse
  split
  · split <;> simp
  simp

theorem disjoint : Separate weights := by
  intro t i j ne
  by_cases eq : i = t.unpair.1
  · exact .inr (by simp [weights, ← eq, ne.symm])
  exact .inl (by simp [weights, eq])

theorem later (hit : run i k = some m) (le : k ≤ n) : run i n = some m :=
  Option.mem_def.mp (evaln_mono le (Option.mem_def.mpr hit))

theorem first (hit : run i k = some m) :
    ∃ b, run i b = some m ∧ ∀ t < b, run i t = none := by
  have ex : ∃ t, run i t = some m := ⟨k, hit⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, fun t lt => ?_⟩
  cases eq : run i t with
  | none => rfl
  | some r =>
    have same := Option.some.inj ((later eq lt.le).symm.trans (Nat.find_spec ex))
    subst r
    exact (Nat.find_min ex lt eq).elim

theorem block (hit : run i k = some m) :
    ∃ b, ∀ j ∈ Ico b (b + m), weights i (Nat.pair i j) = 1 := by
  obtain ⟨b, start, early⟩ := first hit
  have pos : i < b := evaln_bound (Option.mem_def.mpr start)
  refine ⟨b, fun j mem => ?_⟩
  obtain ⟨lo, hi⟩ := mem_Ico.mp mem
  have skip := early (j - m) (by omega)
  simp [weights, pulse, later start lo, skip]

/-- Each row is finitely supported, with no bound supplied on the
last date or on the sum. -/
theorem stops (i : ℕ) : ∃ N, ∀ t ≥ N, weights i t = 0 := by
  by_cases ex : ∃ k m, run i k = some m
  · obtain ⟨k, m, hit⟩ := ex
    have pos : i < k := evaln_bound (Option.mem_def.mpr hit)
    refine ⟨Nat.pair i (k + m), fun t le => ?_⟩
    by_cases eq : i = t.unpair.1
    · have large : k + m ≤ t.unpair.2 := by
        by_contra! lt
        have small := Nat.pair_lt_pair_right i lt
        rw [eq, Nat.pair_unpair] at small
        rw [eq] at le
        exact small.not_ge le
      have yes := later hit (show k ≤ t.unpair.2 by omega)
      have done := later hit (show k ≤ t.unpair.2 - m by omega)
      simp [weights, eq.symm, pulse, yes, done, show t.unpair.2 ≠ 0 by omega]
    simp [weights, eq]
  have no (k) : run i k = none := by
    cases e : run i k with
    | none => rfl
    | some r => exact (ex ⟨k, r, e⟩).elim
  refine ⟨Nat.pair i 0 + 1, fun t late => ?_⟩
  by_cases eq : i = t.unpair.1
  · have ne : t.unpair.2 ≠ 0 := by
      intro zero
      rw [eq, ← zero, Nat.pair_unpair] at late
      omega
    simp [weights, pulse, no, ne]
  simp [weights, eq]

theorem finite (i : ℕ) : FiniteCost (weights i) := by
  obtain ⟨N, done⟩ := stops i
  have zero : FiniteCost (fun _ => (0 : ℚ)) := ⟨fun _ => le_rfl, 0, by simp⟩
  exact zero.of_eventually_le (fun _ => (valid i _).1) ⟨N, fun t le => (done t le).le⟩

theorem basis : Basis weights := (separate_iff valid disjoint).mpr ⟨0, fun i _ => finite i⟩

theorem accepts_all {x : ℕ → ℚ} (unit : UnitRange x) : PassAll weights x := by
  intro i
  exact (finite i).of_eventually_le (fun t => mul_nonneg (valid i t).1 (unit t).1)
    ⟨0, fun t _ => mul_le_of_le_one_right (valid i t).1 (unit t).2⟩

end Delay

end Score

end Rati.LogicalInduction.Compact
