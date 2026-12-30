/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSlowReserve
import Rati.LogicalInduction.CompactSlowInterval
import Rati.LogicalInduction.CompactBarrierPlay

/-!
# A defense of the alternating grid

Given any solvent book within the current bound, choose the
cheaper of two adjacent moves with the quadratic penalty included.
At a block change return to the origin. This controls the aggregate
book of any countable family of causal traders.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slow

open BooleanFrontier
open Universal

variable {n b t : ℕ} {p : Unit → ℚ} {a : Gamble Unit ℚ}

theorem step (fit : p ∈ menus n) (ok : Barrier.Solvent worlds payoff n a)
    (room : BooleanFrontier.value a p ≤ barrier n p) :
    ∃ r ∈ menus (n + 1), BooleanFrontier.value a r ≤ barrier (n + 1) r := by
  have nonneg := interior.quote fit ok
  have near := reachable (x := coord (block n) p) (tick_lt n) (nonneg.trans room)
  have small : |slope (block n) a| ≤ 2 := by
    have high : barrier n p ≤ 1 := limit_le (tick_lt _) _
    linarith only [solvent ok, cost ok fit.1, room, high]
  rw [affine _ _ (block n)] at room
  rcases tomorrow n with ⟨same, ht⟩ | ⟨next, ht⟩
  · obtain ⟨up, down⟩ := neighbours same ht fit near
    rcases either_step room with left | right
    · refine ⟨_, up, ?_⟩
      rw [barrier, same, ht, read_point, at_point]
      exact left
    · refine ⟨_, down, ?_⟩
      rw [barrier, same, ht, read_point, at_point]
      exact right
  · refine ⟨_, zero ht, ?_⟩
    rw [barrier, ht, read_point, at_point, mul_zero, add_zero, next]
    exact reset (tick_lt n) small room

theorem certificate : Barrier.Certificate worlds payoff menus barrier where
  limit n p _ := limit_le (tick_lt n) _
  start := by
    have b0 : block 0 = 0 := by simpa using at_start 0
    have t0 : tick 0 = 0 := by simp [tick]
    refine ⟨_, zero t0, ?_⟩
    rw [barrier, read_point, b0, t0]
    norm_num [limit, reserve, scale, base]
  step _ _ h _ := step h

end Slow

end Rati.LogicalInduction.Compact
