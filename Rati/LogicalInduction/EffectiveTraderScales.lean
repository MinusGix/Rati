/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderProgram
import Rati.LogicalInduction.EffectiveTraderPlay

/-!
# The sharp order of the time needed to force a peak

For a nondecreasing time allowance per unit of wealth, the overhead
has to grow at least logarithmically in the number of dyadic targets
passed. Thus the critical time for target `H` has order `H log log H`.
The estimate concerns the best possible settlement by that time.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program

variable {T : ℕ → ℕ} {C B k : ℕ}

open Finset OpenFrontier

/-- A time allowance `u k` per unit of target `2^k`. -/
def times (u : ℕ → ℕ) (k : ℕ) : ℕ := u k * 2^k

variable {u : ℕ → ℕ}

theorem sparse_of_pointwise (bound : ∀ k, k + 1 ≤ 2 ^ (C * u k)) :
    Sparse (times u) C := by
  intro r _ I ok
  have sub : I ⊆ range (2^(C*r)) := by
    intro k hk
    have le : u k ≤ r := le_of_mul_le_mul_right (ok k hk) (by positivity : 0 < 2^k)
    exact mem_range.mpr ((bound k).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left C le)))
  exact (card_le_card sub).trans (card_range _).le

theorem sparse_iff_pointwise (pos : ∀ k, 0 < u k) (mono : Monotone u) :
    Sparse (times u) C ↔ ∀ k, k + 1 ≤ 2^(C * u k) := by
  refine ⟨fun few k => ?_, sparse_of_pointwise⟩
  rw [← card_range (k + 1)]
  apply few _ (pos k)
  exact fun j hj => Nat.mul_le_mul_right _ (mono (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem anytime_iff_growth (pos : ∀ k, 0 < u k) (mono : Monotone u) :
    Anytime (times u) ↔ ∃ C : ℕ, ∀ k, k + 1 ≤ 2^(C * u k) := by
  rw [anytime_iff]
  have feasible : Feasible (times u) 1 := by
    intro k
    rw [one_mul, times]
    exact le_trans (Nat.le_mul_of_pos_left _ (pos k)) (Nat.le_succ _)
  simp only [show ∃ B, Feasible (times u) B from ⟨1, feasible⟩, true_and,
    sparse_iff_pointwise pos mono]

/-- One fixed factor above the individual horizons is insufficient. -/
theorem no_linear : ¬ Anytime (fun k => 2^k) := by
  intro win
  obtain ⟨C, few⟩ := win.sparse
  let m := 2^C
  have le := few 1 zero_lt_one (range (m+1)) (by simp)
  simp [m] at le

/-- One binary digit is charged even for the initial target. -/
def digits (k : ℕ) : ℕ := (k+1).log2 + 1

theorem digits_le (k : ℕ) : k + 1 ≤ 2^(1 * digits k) := by
  rw [one_mul]
  exact Nat.lt_log2_self.le

theorem sufficient (k : ℕ) : 2 ^ k ≤ times digits k :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem digits_prim : Primrec digits := by
  have test : PrimrecRel (fun n i => 2^i ≤ n) :=
    Primrec.nat_le.comp (dyadic_prim.comp Primrec.snd) Primrec.fst
  have found : Primrec (fun n : ℕ => Nat.findGreatest (fun i => 2^i ≤ n) n) :=
    Primrec.nat_findGreatest Primrec.id test
  refine (Primrec.succ.comp (found.comp Primrec.succ)).of_eq fun k => ?_
  apply congrArg Nat.succ
  have ne := Nat.succ_ne_zero k
  have test' : (2 : ℕ)^(k+1).log2 ≤ k+1 := (Nat.le_log2 ne).mp le_rfl
  have ok := Nat.findGreatest_spec (P := fun i => 2^i ≤ k+1) (Nat.zero_le (k+1)) (by simp)
  exact le_antisymm ((Nat.le_log2 ne).mpr ok)
    (Nat.le_findGreatest (Nat.lt_two_pow_self.trans_le test').le test')

def racer : Rule := Plan.run (times digits) 1

theorem racer_prim : Primrec₂ racer :=
  Plan.run_prim (Primrec.nat_mul.comp digits_prim dyadic_prim) 1

theorem racer_spec :
    Solvent 1 racer ∧ ∀ k, Forces 1 racer (2 ^ k) (40 * times digits k) :=
  Plan.achieve (sparse_of_pointwise digits_le) sufficient

theorem racer_exploits {P : Market ℕ ℚ} (unit : ∀ n, 0 ≤ P n n ∧ P n n ≤ 1) :
    ExploitsStream bits bitPayoff P (trade racer P) := by
  apply exploits racer_spec.1 _ unit
  intro H
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt H (by norm_num : (1 : ℚ) < 2)
  exact ⟨_, (racer_spec.2 k).relax lt.le le_rfl⟩

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
