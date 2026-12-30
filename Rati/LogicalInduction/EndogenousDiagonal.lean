/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EndogenousOrders

/-!
# A bit that reads its own publication price

The threshold is selected from strictly earlier quotes, even discontinuously.
The answer is true precisely when today's price falls strictly below this
threshold. Release is later. The order has a continuous quantity, determined
by the part of the discrepancy outside a chosen margin.
-/

namespace Rati.LogicalInduction.Endogenous

open Adaptive OpenFrontier

/-- The question and the date on which the answer will be published. -/
structure Diagonal where
  clock : Delay
  threshold : (n : ℕ) → (Fin n → ℕ → ℚ) → {p : ℚ // 0 ≤ p ∧ p ≤ 1}

namespace Diagonal

open Bits Delay

variable (D : Diagonal) (P : Prices) {τ r : ℚ}

def constant (c : Delay) (p : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) : Diagonal :=
  ⟨c, fun _ _ => ⟨p, hp⟩⟩

def level (i : ℕ) : ℚ := (D.threshold i (fun d => P d.val)).val

theorem unit (i : ℕ) : 0 ≤ D.level P i ∧ D.level P i ≤ 1 :=
  (D.threshold i _).property

theorem level_past {P Q : Prices} (i : ℕ) (h : ∀ d < i, P d = Q d) :
    D.level P i = D.level Q i := by
  have eq : (fun d : Fin i => P d.val) = (fun d : Fin i => Q d.val) :=
    funext fun d => h d.val d.isLt
  rw [level, level, eq]

/-- Today's quote is known before the answer's release, so the strict
comparison can enter the evidence without entering today's projection. -/
def bits : Bits where
  clock := D.clock
  answer P i := decide (P i i < D.level P i)
  known P Q i h := by
    rw [D.level_past i (fun d hd => h d (hd.trans (D.clock.later i))),
      h i (D.clock.later i)]

theorem answer (i : ℕ) :
    bitPayoff (D.bits.answer P) i = if P i i < D.level P i then 1 else 0 := by
  simp [bits, bitPayoff]

theorem revealed (i : ℕ) (w : World) (hw : w ∈ (D.bits.stream P).atDay (D.clock.due i)) :
    bitPayoff w i = if P i i < D.level P i then 1 else 0 := by
  rw [← D.answer P i]
  simp only [bitPayoff, hw i le_rfl]

/-- Requiring price to equal the Boolean outcome immediately has no solution
at any positive threshold in the unit interval. -/
theorem no_immediate {p : ℚ} (positive : 0 < p) (le : p ≤ 1) (x : ℚ) :
    x ≠ if x < p then 1 else 0 := by
  split <;> linarith

/-- Uniform separation from the endpoints along the actual path suffices. -/
def Interior (r : ℚ) : Prop := ∀ i, r ≤ D.level P i ∧ r ≤ 1 - D.level P i

/-- Distance from the threshold to the endpoint paid at settlement. -/
def buffer (i : ℕ) : ℚ :=
  if P i i < D.level P i then 1 - D.level P i else D.level P i

theorem buffer_nonneg (i : ℕ) : 0 ≤ D.buffer P i := by
  unfold buffer
  split
  · exact sub_nonneg.mpr (D.unit P i).2
  · exact (D.unit P i).1

theorem buffer_le (hr : D.Interior P r) (i : ℕ) : r ≤ D.buffer P i := by
  unfold buffer
  split
  · exact (hr i).2
  · exact (hr i).1

/-- Continuous signed order outside a margin `τ`. At margin zero this is
just the threshold minus the current quote. -/
def request (τ : ℚ) (i : ℕ) : ℚ :=
  max 0 (D.level P i - P i i - τ) - max 0 (P i i - D.level P i - τ)

theorem request_past {P Q : Prices} (τ : ℚ) (i : ℕ) (h : ∀ d ≤ i, P d = Q d) :
    D.request P τ i = D.request Q τ i := by
  rw [request, request, D.level_past i (fun d hd => h d hd.le), h i le_rfl]

theorem request_size (nonneg : 0 ≤ τ) (i : ℕ) :
    |D.request P τ i| = max 0 (|P i i - D.level P i| - τ) := by
  unfold request
  rcases le_total (P i i) (D.level P i) with h | h
  · rw [max_eq_left (by linarith : P i i - D.level P i - τ ≤ 0), sub_zero,
      abs_of_nonneg (le_max_left _ _), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [max_eq_left (by linarith : D.level P i - P i i - τ ≤ 0), zero_sub, abs_neg,
      abs_of_nonneg (le_max_left _ _), abs_of_nonneg (sub_nonneg.mpr h)]

theorem request_bound (i : ℕ) (hp : 0 ≤ P i i ∧ P i i ≤ 1) (nonneg : 0 ≤ τ) :
    |D.request P τ i| ≤ 1 := by
  rw [D.request_size P nonneg, max_le_iff]
  refine ⟨zero_le_one, sub_le_iff_le_add.mpr ?_⟩
  rw [abs_le]
  constructor <;> linarith [D.unit P i]

theorem request_unit (hp : Priced P) (nonneg : 0 ≤ τ) (i : ℕ) :
    |D.request P τ i| ≤ 1 := D.request_bound P i (hp i) nonneg

theorem request_gain (nonneg : 0 ≤ τ) (i : ℕ) :
    D.bits.gain P (D.request P τ) i =
      (|P i i - D.level P i| + D.buffer P i) * |D.request P τ i| := by
  rw [gain, D.answer, D.request_size P nonneg]
  unfold request buffer
  by_cases h : P i i < D.level P i
  · rw [ite_eq_left h, ite_eq_left h, max_eq_left (by linarith : P i i - D.level P i - τ ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr h.le), neg_sub]
    ring
  · rw [ite_eq_right h, ite_eq_right h, max_eq_left (by linarith : D.level P i - P i i - τ ≤ 0),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
    ring

/-- The margin itself supplies a gain per share, even for a threshold
at either endpoint. -/
theorem margin_gain (nonneg : 0 ≤ τ) (i : ℕ) :
    τ * |D.request P τ i| ≤ D.bits.gain P (D.request P τ) i := by
  rw [D.request_gain P nonneg]
  rcases le_total τ |P i i - D.level P i| with h | h
  · exact mul_le_mul_of_nonneg_right
      (h.trans (le_add_of_nonneg_right (D.buffer_nonneg P i))) (abs_nonneg _)
  · rw [D.request_size P nonneg, max_eq_left (sub_nonpos.mpr h), mul_zero, mul_zero]

theorem zero_gain (i : ℕ) :
    D.bits.gain P (D.request P 0) i = (P i i - D.level P i)^2 +
      D.buffer P i * |P i i - D.level P i| := by
  rw [D.request_gain P le_rfl, D.request_size P le_rfl, sub_zero,
    max_eq_right (abs_nonneg _), add_mul, ← sq, sq_abs]

theorem interior_gain (hr : D.Interior P r) (i : ℕ) :
    r * |D.request P 0 i| ≤ D.bits.gain P (D.request P 0) i := by
  rw [D.request_gain P le_rfl]
  exact mul_le_mul_of_nonneg_right
    ((D.buffer_le P hr i).trans (le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg _)

/-- A discontinuous same-day stake. It sells at equality, where the
strict-threshold bit is false. -/
def hard (i : ℕ) : ℚ := if P i i < D.level P i then 1 else -1

@[simp] theorem hard_size (i : ℕ) : |D.hard P i| = 1 := by
  unfold hard
  split <;> simp

/-- Even one gated policy using the discontinuous sign of the current price
would make protection impossible, for every choice of finite delays. -/
theorem hard_exploits (hp : Priced P) (pos : 0 < r) (hr : D.Interior P r) :
    ExploitsStream (D.bits.stream P) bitPayoff P (D.clock.trader (D.hard P)) := by
  by_contra safe
  have edge (i : ℕ) : r * |D.hard P i| ≤ D.bits.gain P (D.hard P) i := by
    rw [hard_size, gain, D.answer]
    unfold hard
    split <;> linarith [hr i]
  obtain ⟨B, hb⟩ := D.bits.volume P _ hp (fun i => (D.hard_size P i).le) pos edge safe
  obtain ⟨n, hn⟩ := exists_nat_gt B
  apply hn.not_ge
  simpa using hb n

end Diagonal

end Rati.LogicalInduction.Endogenous
