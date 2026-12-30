/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# A growing barrier that eventually outruns every computable function

At date `n`, simulate all program-input pairs with index below `Nat.pair n n`.
The largest output seen, padded by `n + 1`, increases strictly with the date.
Increasing the simulation budget gives a primitive recursive approximation
from below. Each date involves only finitely many programs, so its value
eventually stabilizes even when some computations never return.

Once a program's code is below `n`, its run on input `n` is among these
simulations. Every total computable function eventually lies strictly below
the barrier. One can enumerate the strict lower cut, but its complement
would allow a computable search past the barrier.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Effective

open Encodable Denumerable Finset
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_complete evaln_mono exists_code)

/-- Run the pair coded by `k` for `s` steps, using zero while it is unfinished. -/
def simulated (s k : ℕ) : ℕ :=
  (evaln s (ofNat Code k.unpair.1) k.unpair.2).getD 0

private theorem simulated_prim : Primrec₂ simulated := by
  have args : Primrec fun p : ℕ × ℕ => p.2.unpair := Primrec.unpair.comp .snd
  exact Primrec.option_getD.comp (Code.primrec_evaln.comp (Primrec.pair
    (Primrec.pair .fst ((Primrec.ofNat Code).comp (Primrec.fst.comp args)))
    (Primrec.snd.comp args))) (.const 0)

private theorem simulated_mono (k : ℕ) : Monotone (fun s => simulated s k) := by
  intro s t le
  change simulated s k ≤ simulated t k
  unfold simulated
  cases h : evaln s (ofNat Code k.unpair.1) k.unpair.2 with
  | none => exact Nat.zero_le _
  | some x =>
    rw [Option.mem_def.mp (evaln_mono le (Option.mem_def.mpr h))]

private theorem simulated_stable (k : ℕ) : ∃ S, ∀ s ≥ S, simulated s k = simulated S k := by
  by_cases h : ∃ S x, x ∈ evaln S (ofNat Code k.unpair.1) k.unpair.2
  · obtain ⟨S, x, out⟩ := h
    exact ⟨S, fun s le => by
      rw [simulated, simulated, Option.mem_def.mp out, Option.mem_def.mp (evaln_mono le out)]⟩
  · have zero (s : ℕ) : simulated s k = 0 := by
      unfold simulated
      cases eq : evaln s (ofNat Code k.unpair.1) k.unpair.2 with
      | none => rfl
      | some x => exact (h ⟨s, x, eq⟩).elim
    exact ⟨0, fun s _ => (zero s).trans (zero 0).symm⟩

/-- Approximation at date `n` with simulation budget `s`. -/
def approx (n s : ℕ) : ℕ := n + 1 + (range (Nat.pair n n)).sup (simulated s)

theorem approx_prim : Primrec₂ approx := by
  let step (s : ℕ) (p : ℕ × ℕ) := max (simulated s p.1) p.2
  have op : Primrec₂ step :=
    Primrec.nat_max.comp (simulated_prim.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)
  have scan : Primrec₂ fun s m => (range m).sup (simulated s) := by
    refine (Primrec.nat_rec (.const 0) op).of_eq fun s m => ?_
    induction m with
    | zero => simp
    | succ m ih =>
      change step s (m, Nat.rec 0 (fun i acc => step s (i, acc)) m) = _
      rw [ih, range_add_one, sup_insert]
  exact Primrec.nat_add.comp (Primrec.succ.comp .fst)
    (scan.comp .snd (Primrec₂.natPair.comp .fst .fst))

theorem approx_strict (s : ℕ) : StrictMono (fun n => approx n s) := by
  intro n m lt
  have more := (Nat.pair_lt_pair_left n lt).trans (Nat.pair_lt_pair_right m lt)
  exact Nat.add_lt_add_of_lt_of_le (Nat.succ_lt_succ lt) (sup_mono (range_mono more.le))

theorem approx_mono (n : ℕ) : Monotone (approx n) := by
  intro s t le
  exact Nat.add_le_add_left
    (Finset.sup_le fun k hk => (simulated_mono k le).trans (le_sup (f := simulated t) hk)) _

theorem approx_settles (n : ℕ) : ∃ S, ∀ s ≥ S, approx n s = approx n S := by
  choose T stable using simulated_stable
  let S := (range (Nat.pair n n)).sup T
  refine ⟨S, fun s late => ?_⟩
  apply congrArg (n + 1 + ·)
  apply sup_congr rfl
  intro k hk
  have le : T k ≤ S := le_sup hk
  exact (stable k s (le.trans late)).trans (stable k S le).symm

/-- The eventual value of the simulations at each date. -/
noncomputable def barrier (n : ℕ) : ℕ := approx n (Classical.choose (approx_settles n))

theorem approx_stable (n : ℕ) : ∃ S, ∀ s ≥ S, approx n s = barrier n :=
  ⟨_, Classical.choose_spec (approx_settles n)⟩

theorem approx_le (n s : ℕ) : approx n s ≤ barrier n := by
  obtain ⟨S, done⟩ := approx_stable n
  exact ((approx_mono n) (le_max_left s S)).trans_eq (done _ (le_max_right ..))

theorem barrier_strict : StrictMono barrier := by
  intro n m lt
  obtain ⟨S, done⟩ := approx_stable n
  exact (done S le_rfl).symm.trans_lt ((approx_strict S lt).trans_le (approx_le m S))

/-- The date is included in the approximation even before any program halts. -/
theorem lt_barrier (n : ℕ) : n < barrier n :=
  (Nat.le_add_right (n + 1) _).trans (approx_le n 0)

/-- The threshold is explicit once a code for the partial function is fixed. -/
theorem eval_lt_barrier {c : Code} {n x : ℕ} (small : encode c < n) (out : x ∈ c.eval n) :
    x < barrier n := by
  obtain ⟨s, hs⟩ := evaln_complete.mp out
  have mem : Nat.pair (encode c) n ∈ range (Nat.pair n n) :=
    mem_range.mpr (Nat.pair_lt_pair_left n small)
  have le := le_sup (f := simulated s) mem
  rw [simulated, Nat.unpair_pair, ofNat_encode, Option.mem_def.mp hs] at le
  apply lt_of_lt_of_le _ (approx_le n s)
  exact lt_of_le_of_lt le (Nat.lt_add_of_pos_left (Nat.succ_pos n))

theorem barrier_dominates (g : ℕ → ℕ) (h : Computable g) :
    ∃ N, ∀ i ≥ N, g i < barrier i := by
  obtain ⟨c, eq⟩ := exists_code.mp (Partrec.nat_iff.mp h)
  exact ⟨encode c + 1, fun i large => eval_lt_barrier (c := c) large (by rw [eq]; simp)⟩

theorem lt_barrier_iff (n j : ℕ) : j < barrier n ↔ ∃ s, j < approx n s := by
  obtain ⟨S, done⟩ := approx_stable n
  exact ⟨fun h => ⟨S, h.trans_eq (done S le_rfl).symm⟩,
    fun ⟨s, h⟩ => h.trans_le (approx_le n s)⟩

/-- Search for the first stage that witnesses the strict inequality. -/
theorem barrier_re : REPred (fun p : ℕ × ℕ => p.2 < barrier p.1) := by
  have test : PrimrecPred (fun p : (ℕ × ℕ) × ℕ => p.1.2 < approx p.1.1 p.2) :=
    Primrec.nat_lt.comp (Primrec.snd.comp .fst) (approx_prim.comp (Primrec.fst.comp .fst) .snd)
  have search : Partrec (fun p : ℕ × ℕ =>
      Nat.rfind fun s => Part.some (decide (p.2 < approx p.1 s))) :=
    Partrec.rfind test.decide.to_comp.partrec
  apply search.dom_re.of_eq
  intro p
  let P : ℕ →. Bool := fun s => Part.some (decide (p.2 < approx p.1 s))
  refine (Nat.rfind_dom (p := P)).trans ?_
  simp [P, lt_barrier_iff]

/-- Enumerating the other side would compute an upper bound by search. -/
theorem barrier_not_re : ¬ REPred (fun p : ℕ × ℕ => barrier p.1 ≤ p.2) := by
  intro ge
  have test : ComputablePred (fun p : ℕ × ℕ => barrier p.1 ≤ p.2) :=
    ComputablePred.computable_iff_re_compl_re'.mpr
      ⟨ge, barrier_re.of_eq fun _ => not_le.symm⟩
  have exists_bound (n : ℕ) : ∃ j, barrier n ≤ j := ⟨_, le_rfl⟩
  have comp := Computable.find (P := fun n j => barrier n ≤ j) test exists_bound
  obtain ⟨N, dom⟩ := barrier_dominates _ comp
  exact (dom N le_rfl).not_ge (Nat.find_spec (exists_bound N))

end Rati.LogicalInduction.Universal.Effective
