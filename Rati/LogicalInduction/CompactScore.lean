/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalWeights

/-!
# When one cumulative loss controls another

A multiplier together with a summable additive error suffices to
transfer any bounded loss on the unit interval. This criterion will
also turn out to be necessary, even when the inputs are binary.
We use finite totals, so there is no completeness assumption.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f g x : ℕ → R} {w : ℕ → ℕ → R} {i j k m n : ℕ}

def UnitRange (f : ℕ → R) := ∀ t, 0 ≤ f t ∧ f t ≤ 1

def Weights (w : ℕ → ℕ → R) := ∀ i, UnitRange (w i)

def Pass (f x : ℕ → R) := FiniteCost (fun t => f t * x t)

def PassAll (w : ℕ → ℕ → R) (x : ℕ → R) := ∀ i, Pass (w i) x

def Controls (f g : ℕ → R) :=
  ∃ C : R, 0 ≤ C ∧ FiniteCost (fun t => max 0 (g t - C * f t))

/-- Pool the first k losses without normalizing them. -/
def pool (w : ℕ → ℕ → R) (k t : ℕ) := ∑ i ∈ range k, w i t

def average (w : ℕ → ℕ → R) (k t : ℕ) := pool w k t / ((k : R) + 1)

/-- A different multiplier and error are allowed for each requested score. -/
def Basis (w : ℕ → ℕ → R) := ∃ k, ∀ i, Controls (pool w k) (w i)

theorem compare (unit : UnitRange x) (f g : ℕ → R) (C : R) (t : ℕ) :
    g t * x t ≤ C * (f t * x t) + max 0 (g t - C * f t) := by
  let d := max 0 (g t - C * f t)
  have gain : g t ≤ C * f t + d := by
    have diff : g t - C * f t ≤ d := le_max_right ..
    linarith only [diff]
  have loss : d * x t ≤ d := mul_le_of_le_one_right (le_max_left ..) (unit t).2
  have bound := mul_le_mul_of_nonneg_right gain (unit t).1
  change g t * x t ≤ C * (f t * x t) + d
  linarith only [bound, loss]

theorem Controls.transfer (h : Controls f g) (good : UnitRange g) (unit : UnitRange x)
    (ok : Pass f x) : Pass g x := by
  obtain ⟨C, pos, cost⟩ := h
  apply ((ok.scale pos).add cost).of_eventually_le (fun t => mul_nonneg (good t).1 (unit t).1)
  exact ⟨0, fun t _ => compare unit f g C t⟩

theorem Weights.nonneg (h : Weights w) (k t : ℕ) : 0 ≤ pool w k t :=
  sum_nonneg fun i _ => (h i t).1

theorem Weights.entry (h : Weights w) (lt : i < k) (t : ℕ) : w i t ≤ pool w k t :=
  single_le_sum (f := fun j => w j t) (fun j _ => (h j t).1) (mem_range.mpr lt)

theorem Weights.average (h : Weights w) (k : ℕ) : UnitRange (average w k) := by
  intro t
  have le : pool w k t ≤ (k : R) := by
    simpa [pool] using (sum_le_card_nsmul (range k) (fun i => w i t) 1 fun i _ => (h i t).2)
  have pos : 0 < (k : R) + 1 := by positivity
  exact ⟨div_nonneg (h.nonneg k t) pos.le,
    (div_le_one pos).mpr (le.trans (le_add_of_nonneg_right zero_le_one))⟩

theorem pool_iff (h : Weights w) (unit : UnitRange x) :
    Pass (pool w k) x ↔ ∀ i < k, Pass (w i) x := by
  constructor
  · intro ok i lt
    apply ok.of_eventually_le (fun t => mul_nonneg (h i t).1 (unit t).1)
    exact ⟨0, fun t _ => mul_le_mul_of_nonneg_right (h.entry lt t) (unit t).1⟩
  intro each
  induction k with
  | zero => exact ⟨fun _ => by simp [pool], 0, by simp [pool]⟩
  | succ k ih =>
    have prev := ih (fun i lt => each i (Nat.lt_succ_of_lt lt))
    simpa only [Pass, pool, sum_range_succ, add_mul] using
      FiniteCost.add prev (each k (Nat.lt_succ_self _))

theorem average_iff : Pass (average w k) x ↔ Pass (pool w k) x := by
  have pos : 0 < (k : R) + 1 := by positivity
  constructor
  · intro ok
    have eq (t) : ((k : R) + 1) * (average w k t * x t) = pool w k t * x t := by
      rw [average, ← mul_assoc, mul_div_cancel₀ _ pos.ne']
    simpa only [Pass, eq] using FiniteCost.scale ok pos.le
  intro ok
  have eq (t) : ((k : R) + 1)⁻¹ * (pool w k t * x t) = average w k t * x t := by
    rw [average, ← mul_assoc, inv_mul_eq_div]
  simpa only [Pass, eq] using FiniteCost.scale ok (inv_pos.mpr pos).le

theorem sufficient (h : Weights w) (cover : ∀ i, Controls (pool w k) (w i))
    (unit : UnitRange x) : PassAll w x ↔ Pass (average w k) x := by
  rw [average_iff]
  exact ⟨fun ok => (pool_iff h unit).mpr fun i _ => ok i,
    fun ok i => (cover i).transfer (h i) unit ok⟩

end Score

end Rati.LogicalInduction.Compact
