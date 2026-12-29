/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceBinary

/-!
# Searching successive levels of the tree

Check one level repeatedly. Move to the next when the test goes
quiet. If each level eventually stays quiet this yields infinitely
many advances. A permanently active test caps the number of advances.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}
variable {H G : ℕ → Bits} {F : Bits → ℕ → Path → Bits}

def cursor (H : ℕ → Bits) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let i := cursor H n
    if H i n then i else i + 1

def advance (H : ℕ → Bits) : Bits := fun n => !(H (cursor H n) n)

theorem cursor_same (same : ∀ i j, j < n → H i j = G i j) :
    cursor H n = cursor G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cursor, cursor, ih (fun i j lt => same i j (Nat.lt_succ_of_lt lt))]
    simp only [same _ n (Nat.lt_succ_self _)]

theorem advance_same (same : ∀ i j, j ≤ n → H i j = G i j) :
    advance H n = advance G n := by
  rw [advance, advance, cursor_same (fun i j lt => same i j lt.le), same _ n le_rfl]

theorem cursor_mono (H : ℕ → Bits) : Monotone (cursor H) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cursor]
  split <;> omega

theorem stalled (stuck : ∀ n, H i n = true) : Profile.Quiet (advance H) := by
  have cap (n) : cursor H n ≤ i := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [cursor]
      split
      · exact ih
      next miss =>
        exact Nat.succ_le_of_lt (lt_of_le_of_ne ih fun eq => miss (eq.symm ▸ stuck n))
  classical
  let s := (range (i+1)).filter fun k => ∃ n, cursor H n = k
  have mem (n) : cursor H n ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (cap n)), n, rfl⟩
  obtain ⟨N, eq⟩ := (mem_filter.mp (s.max'_mem ⟨_, mem 0⟩)).2
  refine ⟨N, fun n le => ?_⟩
  have upper : cursor H (n+1) ≤ cursor H n :=
    (s.le_max' _ (mem _)).trans (eq.symm.trans_le (cursor_mono H le))
  rw [cursor] at upper
  unfold advance
  split at upper
  next hit => simp [hit]
  omega

theorem ongoing (each : ∀ i, Profile.Quiet (H i)) : ¬ Profile.Quiet (advance H) := by
  rintro ⟨N, no⟩
  have parked (n) (le : N ≤ n) : cursor H n = cursor H N := by
    induction n, le using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      have yes := no n le
      simp only [advance, Bool.not_eq_false'] at yes
      rw [cursor, ite_eq_left yes, ih]
  obtain ⟨M, done⟩ := each (cursor H N)
  have off := no (max N M) (le_max_left ..)
  simp [advance, parked _ (le_max_left N M), done _ (le_max_right N M)] at off

theorem progress_iff (L : Bits → List ℕ → Prop) (u : Bits) (P : Path) :
    ¬ Profile.Quiet (advance (fun i => watch L u i P)) ↔
      Protects bits bitPayoff (bet (watch L) u) P := by
  rw [bet_iff]
  refine ⟨fun over i => ?_, ongoing⟩
  by_contra no
  exact over (stalled (i := i) (Branch.forever_iff.mpr no))

def successes (F : Bits → ℕ → Path → Bits) (u : Bits) (_ : Unit) (P : Path) :=
  advance (fun i => F u i P)

theorem Early.successes (early : Early F) : Early (successes F) := by
  intro u _ n P Q eq
  exact advance_same fun i j le => early u i j P Q fun t lt => eq t (lt.trans_le le)

theorem Read.successes (read : Read F) : Read (successes F) := by
  let H (x : Input) (i) := F (parameter x) i (market x)
  have step (n) : Reads fun x => cursor (H x) n := by
    induction n with
    | zero => exact Reads.const 0
    | succ n ih =>
      exact ih.bind (u := fun i x => if H x i n then i else i+1)
        fun i => (read i n).map (fun b => if b then i else i+1)
  exact fun _ n => (step n).bind (u := fun i x => !(H x i n))
    fun i => (read i n).map Bool.not

end Existence

end Rati.LogicalInduction.Compact
