/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactComputableFirst
import Rati.LogicalInduction.EffectiveBarrier

/-!
# Two obstructions to searching for safe prices

One indexed trader family asks both sides of the barrier comparison.
On one side all simulation stages must pass. On the other side the
opening price can witness a successful stage. Neither solvability nor
its negation is recursively enumerable across this single family.

A second family always admits a constant solution, but the opening
price must encode an upper bound for the barrier. Every computable
opening rule therefore fails at every sufficiently large index.
-/

namespace Rati.LogicalInduction.Compact.ComputableSearch

open OpenFrontier Universal.Effective
open Profile (Path Strategy)
open Rati.LogicalInduction.Compact.Existence (digits)
open scoped Universal.Groups.Program

abbrev Query := Bool × ℕ × ℕ

/-- The Boolean selects the direction of comparison at (i,j). -/
def cut (q : Query) (ds : ℕ × ℕ) : Bool :=
  if q.1 then decide (approx q.2.1 ds.2 ≤ q.2.2)
  else decide (q.2.2 < approx q.2.1 ds.1)

def compareBarrier : Query → Strategy := judge cut

open Primrec in
theorem cut_prim : Primrec₂ cut := by
  have i : Primrec fun p : Query × ℕ × ℕ => p.1.2.1 := fst.comp (snd.comp fst)
  have j : Primrec fun p : Query × ℕ × ℕ => p.1.2.2 := snd.comp (snd.comp fst)
  exact Primrec.ite (Primrec.eq.comp (fst.comp fst) (const true))
    (nat_le.comp (approx_prim.comp i (snd.comp snd)) j).decide
    (nat_lt.comp j (approx_prim.comp i (fst.comp snd))).decide

theorem compare_primitive : Primitive compareBarrier := judge_primitive cut_prim

private theorem all_stages (i j : ℕ) : (∀ s, approx i s ≤ j) ↔ barrier i ≤ j := by
  obtain ⟨S, eq⟩ := approx_stable i
  exact ⟨fun ok => (eq S le_rfl).symm.trans_le (ok S), fun ge s => (approx_le i s).trans ge⟩

theorem compare_upper (i j : ℕ) :
    Solvable (compareBarrier (true, i, j)) ↔ barrier i ≤ j := by
  rw [compareBarrier, judge_solvable, ← all_stages]
  simp [cut]

theorem compare_lower (i j : ℕ) :
    Solvable (compareBarrier (false, i, j)) ↔ j < barrier i := by
  rw [compareBarrier, judge_solvable, lt_barrier_iff]
  simp [cut]

theorem compare_constant (q : Query) :
    Solvable (compareBarrier q) ↔ ∃ p : ℚ, Solves (compareBarrier q) (fun _ _ => p) :=
  judge_constant cut q

private theorem embed (b : Bool) : Computable (fun p : ℕ × ℕ => (b, p)) :=
  (Computable.const b).pair Computable.id

theorem solvable_not_re : ¬ REPred (fun q : Query => Solvable (compareBarrier q)) := by
  intro yes
  exact barrier_not_re ((re_comp yes (embed true)).of_eq fun p => compare_upper p.1 p.2)

theorem unsolvable_not_re : ¬ REPred (fun q : Query => ¬ Solvable (compareBarrier q)) := by
  intro no
  exact barrier_not_re ((re_comp no (embed false)).of_eq fun p =>
    (compare_lower p.1 p.2).not.trans not_lt)

/-- Both negative computability results concern the same fixed
program, using only a triple of discrete parameters. -/
theorem neither_re :
    Primitive compareBarrier ∧ (∀ q, Profile.Funded (compareBarrier q)) ∧
    ¬ REPred (fun q : Query => Solvable (compareBarrier q)) ∧
    ¬ REPred (fun q : Query => ¬ Solvable (compareBarrier q)) :=
  ⟨compare_primitive, funded _, solvable_not_re, unsolvable_not_re⟩

/-- The proposed denominator minus one must dominate every approximation. -/
def demand (i : ℕ) (ds : ℕ × ℕ) : Bool := decide (approx i ds.2 ≤ ds.1)

def requireBound : ℕ → Strategy := judge demand

theorem demand_prim : Primrec₂ demand :=
  (Primrec.nat_le.comp (approx_prim.comp .fst (Primrec.snd.comp .snd))
    (Primrec.fst.comp .snd)).decide

theorem bound_primitive : Primitive requireBound := judge_primitive demand_prim

theorem bound_safe (i : ℕ) (P : Path) :
    ¬ ExploitsStream bits bitPayoff P (requireBound i P) ↔ barrier i ≤ digits P 0 := by
  rw [requireBound, judge_safe, ← all_stages]
  simp [demand]

theorem bound_exists (i : ℕ) : ∃ p : ℚ, Solves (requireBound i) (fun _ _ => p) := by
  rw [requireBound, ← judge_constant, judge_solvable]
  exact ⟨barrier i, fun s => decide_eq_true (approx_le i s)⟩

/-- Even arbitrary later quotes cannot repair a computable first
choice outside a finite set of instances. -/
theorem eventually_wrong {f : ℕ → ℚ} (comp : Computable f) :
    ∃ N, ∀ i ≥ N, ∀ P : Path, P 0 0 = f i →
      ExploitsStream bits bitPayoff P (requireBound i P) := by
  obtain ⟨N, late⟩ := barrier_dominates (fun i => (f i).den - 1) (digit_prim.to_comp.comp comp)
  refine ⟨N, fun i le P price => ?_⟩
  by_contra safe
  have big := (bound_safe i P).mp safe
  rw [digits, price] at big
  exact (late i le).not_ge big

theorem no_selector :
    Primitive requireBound ∧ (∀ i, ∃ p : ℚ, Solves (requireBound i) (fun _ _ => p)) ∧
    ¬ ∃ f : ℕ → ℚ, Computable f ∧
      ∀ i, ∃ P : Path, P 0 0 = f i ∧ Solves (requireBound i) P := by
  refine ⟨bound_primitive, bound_exists, ?_⟩
  rintro ⟨_, comp, solves⟩
  obtain ⟨N, wrong⟩ := eventually_wrong comp
  obtain ⟨P, price, _, safe⟩ := solves N
  exact safe (wrong N le_rfl P price)

end Rati.LogicalInduction.Compact.ComputableSearch
