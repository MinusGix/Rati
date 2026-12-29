/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderProgram
import Rati.LogicalInduction.EffectiveTraderLocalProgram

/-!
# Locally constant rules meet the same deadlines

To allow for rounding, aim for twice the original target and trade
at half size. Doubling every target adds at most one
index to each count. Thus the time allowance still only needs one
constant factor. Computability and primitive recursiveness of the
deadlines both pass to the resulting rule.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program

variable {T : ℕ → ℕ} {C B k : ℕ}

open Finset

namespace Plan

def twice (T : ℕ → ℕ) (k : ℕ) : ℕ := 2 * normalize T (k-1)

theorem twice_lower (T : ℕ → ℕ) (k : ℕ) : 2 ^ k ≤ twice T k := by
  cases k with
  | zero => simp [twice, normalize]; omega
  | succ k =>
    rw [twice, pow_succ', Nat.succ_sub_one]
    exact Nat.mul_le_mul_left _ (le_max_left ..)

theorem twice_sparse (few : Sparse T C) : Sparse (twice T) (C + 1) := by
  intro r pos I ok
  let J := I.image (fun k => k-1)
  have due (n : ℕ) (mem : n ∈ J) : T n ≤ r * 2^n := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp mem
    have le := ok k hk
    rw [twice] at le
    have bound : r * 2^k ≤ 2 * (r * 2^(k-1)) := by
      rw [mul_left_comm, ← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact (le_max_right ..).trans (le_of_mul_le_mul_left (le.trans bound) (by decide))
  have count : (I.erase 0).card ≤ J.card := by
    apply card_le_card_of_injOn (fun k => k-1)
    · exact fun k h => mem_image_of_mem _ (mem_of_mem_erase h)
    intro a ha b hb eq
    have a0 := (mem_erase.mp ha).1
    have b0 := (mem_erase.mp hb).1
    dsimp at eq
    omega
  have sub : I ⊆ insert 0 (I.erase 0) := by
    intro i hi
    by_cases eq : i = 0 <;> simp [eq, hi]
  refine (card_le_card sub).trans ((card_insert_le ..).trans
    ((Nat.add_le_add_right (count.trans (few _ pos J due)) 1).trans ?_))
  have nn : 0 < 2^(C*r) := by positivity
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show C*r+1 ≤ (C+1)*r by rw [Nat.succ_mul]; omega))
  rw [pow_succ]
  omega

end Plan

/-- Half of the opening unit pays for all future rounding errors. -/
def localTrader (T : ℕ → ℕ) (C : ℕ) : Rule :=
  imitate (Plan.run (Plan.twice T) (C+1)) 1 (1/2)

theorem localTrader_local (T : ℕ → ℕ) (C : ℕ) : LocallyConstant (localTrader T C) :=
  imitate_local _ zero_lt_one _

theorem localTrader_spec (can : Feasible T B) (few : Sparse T C) :
    Solvent 1 (localTrader T C) ∧ ∀ k, Forces 1 (localTrader T C) (2 ^ k)
      (16 * (2 * (C+1) + 3) * (B+1) * T k) := by
  obtain ⟨safe, hit⟩ := Plan.achieve (Plan.twice_sparse few) (Plan.twice_lower T)
  refine ⟨?_, fun k => ?_⟩
  · simpa only [localTrader, show (1/2 : ℚ) * (1 + 1) = 1 by norm_num] using
      safe.simulate zero_lt_one (by norm_num : (0 : ℚ) ≤ 1/2)
  by_cases zero : T k = 0
  · have low : 2^k ≤ 1 := by simpa [zero] using can k
    rw [zero, mul_zero]
    intro s _ len h
    rw [List.length_eq_zero_iff.mp len, Below] at h
    exact h.not_ge (by exact_mod_cast low)
  have le : normalize T k ≤ (B+1) * T k := by
    rw [normalize, Nat.succ_mul]
    have := can k
    omega
  have bound := (hit (k+1)).simulate zero_lt_one (by norm_num : (0 : ℚ) < 1/2)
  rw [show (1/2 : ℚ) * (1 + 1) = 1 by norm_num,
    show (1/2 : ℚ) * 2^(k+1) = 2^k by rw [pow_succ]; ring] at bound
  apply bound.relax le_rfl
  rw [Plan.twice, Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 le)).trans (le_of_eq (by ring))

theorem localTrader_prim (comp : Primrec T) (C : ℕ) : Primrec₂ (localTrader T C) := by
  have norm : Primrec (normalize T) := Primrec.nat_max.comp dyadic_prim comp
  have twice : Primrec (Plan.twice T) :=
    Primrec.nat_mul.comp (.const 2) (norm.comp (Primrec.nat_sub.comp .id (.const 1)))
  exact imitate_prim (Plan.run_prim twice _) _ _

theorem localTrader_comp (comp : Computable T) (C : ℕ) : Computable₂ (localTrader T C) := by
  have norm : Computable (normalize T) :=
    Primrec.nat_max.to_comp.comp dyadic_prim.to_comp comp
  have twice : Computable (Plan.twice T) := Primrec.nat_mul.to_comp.comp (.const 2)
    (norm.comp (Primrec.nat_sub.comp .id (.const 1)).to_comp)
  exact imitate_comp (Plan.run_comp twice _) _ _

/-- The deadline test can be made with any extra property of the
constructed traders. -/
theorem local_anytime_iff {A : Rule → Prop} (admitted : ∀ C, A (localTrader T C)) :
    Anytime T ↔ ∃ (f : Rule) (c : ℕ), 0 < c ∧ A f ∧ LocallyConstant f ∧
      Solvent 1 f ∧ ∀ k, Forces 1 f (2 ^ k) (c * T k) := by
  constructor
  · intro win
    obtain ⟨⟨B, can⟩, C, few⟩ := anytime_iff.mp win
    exact ⟨_, 16 * (2 * (C+1) + 3) * (B+1), by positivity, admitted C,
      localTrader_local T C, localTrader_spec can few⟩
  rintro ⟨f, c, pos, _, _, safe, hit⟩
  exact ⟨f, c, pos, safe, hit⟩

/-- For primitive recursive deadlines, arbitrary traders give no
asymptotic advantage over primitive recursive locally constant ones. -/
theorem anytime_prim_iff (comp : Primrec T) :
    Anytime T ↔ ∃ (f : Rule) (c : ℕ), 0 < c ∧ Primrec₂ f ∧ LocallyConstant f ∧
      Solvent 1 f ∧ ∀ k, Forces 1 f (2 ^ k) (c * T k) :=
  local_anytime_iff (localTrader_prim comp)

theorem anytime_comp_iff (comp : Computable T) :
    Anytime T ↔ ∃ (f : Rule) (c : ℕ), 0 < c ∧ Computable₂ f ∧ LocallyConstant f ∧
      Solvent 1 f ∧ ∀ k, Forces 1 f (2 ^ k) (c * T k) :=
  local_anytime_iff (localTrader_comp comp)

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
