/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastComplexity

/-!
# A price-blind polynomial calendar

Buy one unit on ordinary days. On day k³ instead sell k units.
The single program sees only the length of the history. It will be
used for discounts arising from Gibbs posteriors.
-/

namespace Rati.LogicalInduction.Forecast

namespace Calendar

open BitCost

def count (n i : ℕ) : ℚ := if i^3 = n then (i:ℚ) + 1 else 0

def schedule (n : ℕ) : ℚ := 1 - ∑ i ∈ Finset.range (n+1), count n i

theorem sale (k : ℕ) : schedule (k^3) = -(k : ℚ) := by
  have le : k ≤ k^3 := Nat.le_self_pow (by decide) _
  unfold schedule
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp [count]
  intro j _ hj
  have ne : j^3 ≠ k^3 := fun e => hj (Nat.pow_left_injective (by decide : 3 ≠ 0) e)
  simp [count, ne]

theorem buy {n : ℕ} (h : ∀ k : ℕ, k^3 ≠ n) : schedule n = 1 := by
  simp [schedule, count, h]

theorem shares_le (n : ℕ) : schedule n ≤ 1 := by
  unfold schedule
  apply sub_le_self
  refine Finset.sum_nonneg fun i _ => ?_
  unfold count
  split <;> positivity

theorem fast_count : Fast (fun z : ℕ × ℕ => count z.1 z.2) := by
  have a : Fast (fun z : ℕ × ℕ => (z.2:ℚ)^3) := by
    simpa only [pow_succ, pow_zero, one_mul] using
      ((Fast.snd (α := ℕ) (β := ℕ)).asRat.mul Fast.snd.asRat).mul Fast.snd.asRat
  have b : Fast (fun z : ℕ × ℕ => if (z.2:ℚ)^3 ≤ z.1 then
      (if (z.1:ℚ) ≤ (z.2:ℚ)^3 then (z.2:ℚ)+1 else 0) else 0) := by
    have c : Fast (fun z : ℕ × ℕ => (z.1:ℚ)) := Fast.fst.asRat
    exact Fast.ite (P := fun z : ℕ × ℕ => (z.2:ℚ)^3 ≤ z.1) (a.le c)
      (Fast.ite (P := fun z : ℕ × ℕ => (z.1:ℚ) ≤ (z.2:ℚ)^3) (c.le a)
        (Fast.snd.asRat.add (Fast.const 1)) (Fast.const 0)) (Fast.const 0)
  refine b.congr fun z => ?_
  unfold count
  split_ifs <;> first | rfl | exfalso; norm_cast at *; omega

theorem fast_schedule : Fast (fun w : Word => schedule w.length) := by
  have a := fast_count.comp (((Fast.fst (α := Word) (β := ℕ)).length).pair Fast.snd)
  simpa only [sum_range_eq, schedule] using (Fast.const 1).sub (Fast.id.range_succ.map a).sum

theorem fast_orders : Fast (place fun w => schedule w.length) := fast_place fast_schedule

end Calendar

end Rati.LogicalInduction.Forecast
