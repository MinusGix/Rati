/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadCost

/-!
# A single feasible position witnessing failure at every scale

Each of countably many objectives has unbounded value on the set of
feasible positions. For each objective and target, select a position
whose tail pays for that target even after a geometric reduction.
Start the j-th position on date j. Only finitely many terms enter each
coordinate, so their combined stake remains rational. The exposure
bound follows by adding the individual bounds with the same weights.

This argument does not require settlement or any ordering among the
objectives. Applied to the moving signal floors, it gives a common
stake for every stage of the trading strategy.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset
open Moving.Gate (floor floor_nn mesh mesh_pos mesh_sum index_spec index_le limit_unit)

variable {σ World : Type*} {W : WorldStream World} {pay : World → ℕ → ℚ}
  {a : ℕ → ℚ} {s : ℕ → ℚ → σ}

/-- Start position `j` on date `j` with its allotted share of the
exposure limit. Omitting its earlier purchases can only reduce losses. -/
theorem feasible_sum (h : OpenDays W pay) {y : ℕ → ℕ → ℚ}
    (fit : ∀ j, Feasible W pay (y j)) {p : ℕ → ℚ} (nn : ∀ j, 0 ≤ p j)
    (cap : ∀ t, ∑ j ∈ range t, p j ≤ 1) :
    Feasible W pay (fun i => ∑ j ∈ range (i + 1), p j * y j i) := by
  refine ⟨fun i => sum_nonneg fun j _ => mul_nonneg (nn j) ((fit j).1 i), fun n w hw => ?_⟩
  calc
    _ ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), p j * y j i * (1 - pay w i) := by
      refine sum_le_sum fun i hi => ?_
      simp only [sum_mul]
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ le)) fun j _ _ =>
        mul_nonneg (mul_nonneg (nn j) ((fit j).1 i)) (h.loss hw le).1
    _ = ∑ j ∈ range (n + 1), p j * (∑ i ∈ range (n + 1), y j i * (1 - pay w i)) := by
      rw [sum_comm]
      simp only [mul_sum, mul_assoc]
    _ ≤ ∑ j ∈ range (n + 1), p j :=
      sum_le_sum fun j _ => mul_le_of_le_one_right (nn j) ((fit j).2 n w hw)
    _ ≤ 1 := cap _

private theorem expensive_tail (h : OpenDays W pay) (nn : ∀ i, 0 ≤ a i)
    (lack : ¬ Cost W pay a) (m : ℕ) (B : ℚ) :
    ∃ x, Feasible W pay x ∧ ∃ n, B < ∑ i ∈ Ico m n, x i * a i := by
  have more : ∃ x, Feasible W pay x ∧ ∃ n,
      (∑ i ∈ range m, a i) + B < ∑ i ∈ range n, x i * a i := by
    by_contra! small
    exact lack ⟨nn, _, small⟩
  obtain ⟨x, hx, n, large⟩ := more
  have first : (∑ i ∈ range m, x i * a i) ≤ ∑ i ∈ range m, a i :=
    sum_le_sum fun i _ => mul_le_of_le_one_left (nn i) (hx.le_one h i)
  have later := large.trans_le (sum_le_sum_of_subset_of_nonneg
    (range_mono (le_max_right m n)) fun i _ _ => mul_nonneg (hx.1 i) (nn i))
  rw [← sum_range_add_sum_Ico _ (le_max_left m n)] at later
  exact ⟨x, hx, max m n, lt_of_add_lt_add_left ((add_le_add first le_rfl).trans_lt later)⟩

/-- A common witness for countably many nonnegative objectives of
unbounded cost. None of the objectives has to dominate the others. -/
theorem simultaneous (h : OpenDays W pay) {f : ℕ → ℕ → ℚ}
    (nn : ∀ k i, 0 ≤ f k i) (lack : ∀ k, ¬ Cost W pay (f k)) :
    ∃ x, Feasible W pay x ∧ ∀ k : ℕ, ∀ B : ℚ, ∃ n, B < ∑ i ∈ range n, x i * f k i := by
  let p (j : ℕ) := mesh j / 2
  have pos (j : ℕ) : 0 < p j := half_pos (mesh_pos j)
  have cap (t : ℕ) : ∑ j ∈ range t, p j ≤ 1 := by
    unfold p
    rw [← sum_div]
    linarith only [mesh_sum t, mesh_pos t]
  choose y fit last high using fun j : ℕ =>
    expensive_tail h (nn j.unpair.1) (lack j.unpair.1) j (j.unpair.2 / p j)
  let x (i : ℕ) := ∑ j ∈ range (i + 1), p j * y j i
  have feasible : Feasible W pay x := feasible_sum h fit (fun j => (pos j).le) cap
  refine ⟨x, feasible, fun k B => ?_⟩
  obtain ⟨N, large⟩ := exists_nat_gt B
  let j := Nat.pair k N
  have hit : (N : ℚ) / p j < ∑ i ∈ Ico j (last j), y j i * f k i := by
    simpa only [j, Nat.unpair_pair] using high j
  refine ⟨last j, large.trans (((div_lt_iff₀' (pos j)).mp hit).trans_le ?_)⟩
  rw [mul_sum]
  have sub : Ico j (last j) ⊆ range (last j) := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    fun i _ _ => mul_nonneg (feasible.1 i) (nn k i))
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  have term : j ∈ range (i + 1) := mem_range.mpr (Nat.lt_succ_of_le (mem_Ico.mp hi).1)
  exact mul_le_mul_of_nonneg_right (single_le_sum
    (fun r _ => mul_nonneg (pos r).le ((fit r).1 i)) term) (nn k i)

/-- Mesh rounding costs at most two additional units, uniformly
over feasible positions. -/
theorem windows_of_floor (h : OpenDays W pay) {k : ℕ} (cost : Cost W pay (floor s k)) :
    Windows W pay s := by
  have dyadic : FiniteCost mesh := ⟨fun i => (mesh_pos i).le, 2, fun n => by
    linarith only [mesh_sum n, mesh_pos n]⟩
  refine ⟨Signal.limit k, (limit_unit k).1, (limit_unit k).2, _,
    cost.add (Cost.of_finiteCost h dyadic), fun n => ?_⟩
  obtain ⟨b, dense⟩ := index_spec s k n
  exact ⟨b, fun l r lo => dense l r ((index_le s k n).trans_lt lo)⟩

theorem exists_stake (h : OpenDays W pay) (lack : ¬ Windows W pay s) :
    ∃ x, Feasible W pay x ∧ ∀ k : ℕ, ∀ B : ℚ, ∃ n,
      B < ∑ i ∈ range n, x i * floor s k i :=
  simultaneous h (floor_nn s) (fun _ cost => lack (windows_of_floor h cost))

/-- If every position admits some objective of finite cost, one
objective works with a common bound on all feasible positions. -/
theorem exists_cost_iff (h : OpenDays W pay) {f : ℕ → ℕ → ℚ} (nn : ∀ k i, 0 ≤ f k i) :
    (∃ k, Cost W pay (f k)) ↔
      ∀ x, Feasible W pay x → ∃ k, FiniteCost (fun i => x i * f k i) := by
  constructor
  · rintro ⟨k, _, B, cap⟩ x hx
    exact ⟨k, fun i => mul_nonneg (hx.1 i) (nn k i), B, cap x hx⟩
  intro pointwise
  by_contra! lack
  obtain ⟨x, hx, high⟩ := simultaneous h nn lack
  obtain ⟨k, _, B, cap⟩ := pointwise x hx
  obtain ⟨n, hit⟩ := high k B
  exact hit.not_ge (cap n)

/-- The window condition is equivalent to a bounded cost at some
fixed stage of the mesh search. -/
theorem windows_iff_floor (h : OpenDays W pay) :
    Windows W pay s ↔ ∃ k, Cost W pay (floor s k) := by
  refine ⟨?_, fun ⟨_, cost⟩ => windows_of_floor h cost⟩
  rintro ⟨c, pos, _, a, ⟨nn, B, cap⟩, hits⟩
  obtain ⟨k, high⟩ := exists_nat_gt (1 / c)
  have right : Signal.limit k ≤ c := by
    unfold Signal.limit
    rw [div_le_iff₀ (by positivity)]
    apply le_trans (pow_le_one₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num))
    rw [mul_comm, ← div_le_iff₀ pos]
    exact high.le.trans (le_add_of_nonneg_right zero_le_one)
  have left (i : ℕ) : floor s k i ≤ a i := by
    by_contra! big
    obtain ⟨b, dense⟩ := hits i
    exact Moving.Gate.blocked s ((nn i).trans_lt big)
      ⟨b, fun l r lo lt hi => dense l r (big.trans lo) lt (hi.trans_le right)⟩
  refine ⟨k, floor_nn s k, B, fun x hx n => ?_⟩
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (left i) (hx.1 i)).trans (cap x hx n)

/-- Even allowing a separate stage and bound for each feasible
position gives exactly the original window condition. -/
theorem windows_iff_stakes (h : OpenDays W pay) :
    Windows W pay s ↔
      ∀ x, Feasible W pay x → ∃ k, FiniteCost (fun i => x i * floor s k i) :=
  (windows_iff_floor h).trans (exists_cost_iff h (floor_nn s))

end Rati.LogicalInduction.Universal.Effective.Load
