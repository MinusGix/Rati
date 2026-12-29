/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderEndpoint
import Rati.LogicalInduction.EffectiveTraderHorizonProgram
import Rati.LogicalInduction.EffectiveTraderLocalDeadlines
import Rati.LogicalInduction.EffectiveTraderScales
import Rati.LogicalInduction.EffectiveTraderUniformClosure

/-!
# Sharp effects of continuity on the bit frontier

Local constancy on the entire rational tape permits all strict
finite-horizon targets and the optimal asymptotic order. Uniform
continuity in today's quote alone permits simultaneous protection
against countably many such rules.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program

variable {f : Rule} {s t : List ℚ} {q b w H d : ℚ} {N : ℕ}
open OpenFrontier

theorem LocallyConstant.continuous (localRule : LocallyConstant f)
    (valid : Valid s) (lo : 0 ≤ d) (hi : d ≤ 1) : PointContinuous f s d := by
  intro ε pos
  obtain ⟨δ, dp, same⟩ := localRule s valid d lo hi
  have close : List.Forall₂ (fun x y => |x-y| ≤ δ) s s := by
    clear valid same
    induction s with
    | nil => exact .nil
    | cons x s ih => exact .cons (by simpa using dp.le) ih
  refine ⟨δ, dp, fun x xl xh dx => ?_⟩
  rw [same s valid close x xl xh dx, sub_self, abs_zero]
  exact pos.le

/-- The supremum is unattainable even with continuity only at the
opening fair quote. Every strictly lower target is attained with
local constancy on the entire rational tape. -/
theorem local_horizon_iff (pos : 0 < N) :
    (∃ f : Rule, Primrec₂ f ∧ LocallyConstant f ∧ Solvent 1 f ∧ Forces 1 f H N) ↔
      H < (N : ℚ) + 1 := by
  constructor
  · rintro ⟨f, _, reg, safe, hit⟩
    apply strict pos safe hit
    exact reg.continuous (by simp [Valid]) (by positivity)
      ((div_le_one (by positivity)).mpr (by simp))
  intro lt
  let a := max 0 (H / (N+1 : ℚ))
  have plus : 0 < (N : ℚ) + 1 := by positivity
  have ok : 0 ≤ a := le_max_left _ _
  have small : a < 1 := max_lt zero_lt_one ((div_lt_one plus).mpr lt)
  have high : H ≤ ((N : ℚ) + 1) * a := by
    rw [mul_comm]
    exact (div_le_iff₀ plus).mp (le_max_right _ _)
  have ep := sub_pos.mpr small
  obtain ⟨safe, hit⟩ := Horizon.optimal ok high
  refine ⟨_, imitate_prim (Horizon.rule_prim a N) (1-a) 1, imitate_local _ ep _, ?_, ?_⟩
  · simpa using safe.simulate ep zero_le_one
  simpa using hit.simulate ep zero_lt_one

/-- An explicit primitive recursive rule which reads only rational
quotes. Its decisions are locally constant on all valid tapes. -/
def localRacer : Rule := imitate racer 1 (1/2)

theorem localRacer_prim : Primrec₂ localRacer := imitate_prim racer_prim _ _

theorem localRacer_local : LocallyConstant localRacer := imitate_local _ zero_lt_one _

theorem localRacer_spec :
    Solvent 1 localRacer ∧ ∀ k, Forces 1 localRacer (2 ^ k) (80 * 2^k * digits (k+1)) := by
  have one : (1/2 : ℚ) * (1 + 1) = 1 := by norm_num
  constructor
  · simpa only [localRacer, one] using
      racer_spec.1.simulate zero_lt_one (by norm_num : (0 : ℚ) ≤ 1/2)
  intro k
  have hit := (racer_spec.2 (k+1)).simulate zero_lt_one (by norm_num : (0 : ℚ) < 1/2)
  rw [one, show (1/2 : ℚ) * 2^(k+1) = 2^k by rw [pow_succ]; ring,
    show 40 * times digits (k+1) = 80 * 2^k * digits (k+1) by
      unfold times
      rw [pow_succ]
      ring] at hit
  exact hit

theorem localRacer_exploits {P : Market ℕ ℚ} (unit : ∀ n, 0 ≤ P n n ∧ P n n ≤ 1) :
    ExploitsStream bits bitPayoff P (trade localRacer P) := by
  apply exploits localRacer_spec.1 _ unit
  intro H
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt H (by norm_num : (1 : ℚ) < 2)
  exact ⟨_, (localRacer_spec.2 k).relax lt.le le_rfl⟩

theorem localRacer_irregular : ¬ Regular localRacer := by
  intro reg
  obtain ⟨P, core, _, safe⟩ := regular_exists (Set.countable_singleton localRacer)
    (by simpa using reg)
  exact safe _ ⟨localRacer, Set.mem_singleton _, rfl⟩ (localRacer_exploits fun n => core.unit n n)

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
