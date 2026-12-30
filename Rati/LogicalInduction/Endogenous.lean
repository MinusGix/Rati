/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EndogenousBounds

/-!
# An endogenous market for delayed diagonal bits

Day `n` prices bit `n`. Strictly later, evidence fixes its answer according
to whether its publication price fell below a threshold chosen from the
public past. The checked firm constructs the stream and the prices together.

`Diagonal.construct` gives the unique run of this maker for any proposal and
any further countable bank of adaptive policies. It proves tracking, with
absolute summability at interior thresholds, even for unbounded delays.
`Diagonal.no_policy` separates this result from a discontinuous same-day bet.
-/

namespace Rati.LogicalInduction.Endogenous

open Adaptive OpenFrontier

namespace Diagonal

open Bits Delay

variable (D : Diagonal) (base : ℕ → Policy ℕ) (propose : Proposal)

/-- The executable rule. Only the projections and published prefix available
on a given day enter the price search. -/
def publish : Prices := D.bits.feedback.run (D.bank base) propose

/-- The claims, their joint survival and settlement, the firm checks and
the price conclusions all concern the very same path. -/
structure Solution (P : Prices) : Prop where
  fixed : market (D.bits.tables P) (D.bits.feedback.unit P) (D.bank base) propose = P
  unit : ∀ n i, 0 ≤ P n i ∧ P n i ≤ 1
  limit : (D.bits.stream P).limit = {D.bits.answer P}
  settle : ∀ n, ∀ w ∈ (D.bits.stream P).atDay (D.clock.due n),
    bitPayoff w n = if P n n < D.level P n then 1 else 0
  checks : ∀ N, CheckedThrough (D.bits.tables P) (D.bank base) P N
  safe : D.Protected P base
  tracking : ∀ ε : ℚ, 0 < ε → ∃ s, ∀ i ≥ s, |P i i - D.level P i| < ε
  absolute : ∀ r : ℚ, 0 < r → D.Interior P r → FiniteVolume (fun i => P i i - D.level P i)

/-- The ordinary adaptive market run on the completed stream reproduces
the recursive output. The registration proofs use continuous orders only. -/
theorem construct : D.Solution base propose (D.publish base propose) := by
  let P := D.publish base propose
  have hp : Priced P :=
    fun i => D.bits.feedback.prices (D.bank base) propose i i
  have safe : D.Protected P base := D.bits.feedback.run_li (D.bank base) propose
  refine ⟨D.bits.feedback.fixed _ _, D.bits.feedback.prices _ _, D.bits.unique_world P,
    D.revealed P, D.bits.feedback.checked_run _ _, safe,
    fun _ pos => D.tracks P base hp safe pos, fun r pos inside => ?_⟩
  apply D.absolute_of_first P hp pos inside
  rw [D.policy_eq]
  exact safe _ (D.member P base 0)

/-- Uniqueness is relative to the chosen maker, policy bank and proposer.
It is the fixed equation in `Solution` that yields this uniqueness. -/
theorem exists_unique : ∃! P, D.Solution base propose P :=
  ⟨D.publish base propose, D.construct base propose, fun P h =>
    ((D.bits.feedback.fixed_iff (D.bank base) propose P).mp h.fixed).symm⟩

namespace Solution

variable {D : Diagonal} {base : ℕ → Policy ℕ} {propose : Proposal} {P : Prices}

theorem base_safe (sol : D.Solution base propose P) :
    IsLogicalInductorStream (D.bits.stream P) bitPayoff
      (Set.range fun k => (base k).toTrader P) P := by
  rintro _ ⟨k, rfl⟩
  exact sol.safe _ (D.base_member P base k)

theorem next_bound (sol : D.Solution base propose P) (next : D.clock = tomorrow) (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), D.loss P i) < 24 :=
  D.checked_tomorrow next (sol.checks N) rfl

/-- A bound on the number of errors at a given scale, uniform in the
horizon. It gives no fixed date for the last error. -/
theorem next_count (sol : D.Solution base propose P) (next : D.clock = tomorrow)
    (N : ℕ) {ε : ℚ} (pos : 0 < ε) :
    (((Finset.range (N+1)).filter fun i => ε ≤ |P i i - D.level P i|).card : ℚ) *
      ε^2 < 24 := by
  apply lt_of_le_of_lt _ (sol.next_bound next N)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  have nonneg (i : ℕ) : 0 ≤ D.buffer P i * |P i i - D.level P i| :=
    mul_nonneg (D.buffer_nonneg P i) (abs_nonneg _)
  calc
    _ ≤ ∑ i ∈ (Finset.range (N+1)).filter (fun i => ε ≤ |P i i - D.level P i|),
          D.loss P i := by
      apply Finset.sum_le_sum
      intro i hi
      have le := pow_le_pow_left₀ pos.le (Finset.mem_filter.mp hi).2 2
      rw [sq_abs] at le
      exact le.trans (le_add_of_nonneg_right (nonneg i))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun i _ _ => add_nonneg (sq_nonneg _) (nonneg i))

end Solution

/-- No adaptive expression policy represents the discontinuous gated bet
on every bounded market. Otherwise put that very policy in the base bank. -/
theorem no_policy {r : ℚ} (pos : 0 < r)
    (inside : ∀ P, Priced P → D.Interior P r) :
    ¬ ∃ π : Policy ℕ, ∀ P : Prices, (∀ n i, 0 ≤ P n i ∧ P n i ≤ 1) →
      π.toTrader P = D.clock.trader (D.hard P) := by
  rintro ⟨π, same⟩
  let b := fun _ : ℕ => π
  let a : Proposal := fun _ _ _ => 0
  let P := D.publish b a
  have sol := D.construct b a
  have hp : Priced P := fun i => sol.unit i i
  have valid := sol.base_safe _ (Set.mem_range_self 0)
  change ¬ ExploitsStream _ _ _ (π.toTrader P) at valid
  rw [same P sol.unit] at valid
  exact valid (D.hard_exploits P hp pos (inside P hp))

/-- For fixed interior thresholds the result is stronger than convergence.
It gives a uniform bound on the cumulative absolute diagonal errors. -/
theorem constant_absolute (c : Delay) (p : ℚ) (positive : 0 < p) (below : p < 1) :
    let F := constant c p ⟨positive.le, below.le⟩
    let P := F.publish base propose
    ∃ B : ℚ, ∀ N, ∑ i ∈ Finset.range N, |P i i - p| ≤ B :=
  (construct (constant c p ⟨positive.le, below.le⟩) base propose).absolute
    (min p (1-p)) (lt_min positive (sub_pos.mpr below))
    (fun _ => ⟨min_le_left _ _, min_le_right _ _⟩)

end Diagonal

end Rati.LogicalInduction.Endogenous
