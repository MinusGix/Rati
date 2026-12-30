/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EndogenousBits

/-!
# Controlling exposure for arbitrarily delayed answers

A trader submits the requested order only if earlier open orders have
total absolute size below one. The decision uses earlier requests and known
release dates. If each unit traded realizes a fixed positive gain at
settlement, protection forces the total requested volume to be finite.

The key implication is from filled volume back to requested volume.
Bounded partial sums make the tail of filled volume small. Once all
orders in the finite head settle, every later request goes through.
There is no bound on the number of unsettled bits or their delays.
-/

namespace Rati.LogicalInduction.Endogenous

open Adaptive OpenFrontier

namespace Delay

variable (c : Delay) (q : ℕ → ℚ)

/-- At the start of day `n` keep a forecast of outstanding volume on each
date `m≥n` from previously accepted requests, assuming no further trading. -/
def openVolume : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | n+1 =>
    let earlier := openVolume n
    let size := if earlier n < 1 then |q n| else 0
    fun m => earlier m + if m < c.due n then size else 0

def fill (n : ℕ) : ℚ := if c.openVolume q n n < 1 then q n else 0

noncomputable def trader : Trader ℕ ℚ := fun i => Finsupp.single i (c.fill q i)

/-- Only earlier requests determine the gate. -/
theorem past {q r : ℕ → ℚ} (n : ℕ) (h : ∀ i < n, q i = r i) :
    c.openVolume q n = c.openVolume r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [openVolume, openVolume, ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

theorem account (n m : ℕ) :
    c.openVolume q n m =
      ∑ i ∈ Finset.range n, if m < c.due i then |c.fill q i| else 0 := by
  induction n with
  | zero => simp [openVolume]
  | succ n ih =>
    rw [Finset.sum_range_succ, openVolume]
    dsimp only
    rw [ih]
    simp [fill, apply_ite abs]

theorem monotone_due (n : ℕ) : Antitone (c.openVolume q n) := by
  intro i j le
  rw [account, account]
  apply Finset.sum_le_sum
  intro t _
  split_ifs with hj hi
  · exact le_rfl
  · exact False.elim (hi (le.trans_lt hj))
  · exact abs_nonneg _
  · exact le_rfl

theorem reserve (n : ℕ) (size : ∀ i ≤ n, |q i| ≤ 1) :
    c.openVolume q (n+1) n ≤ 2 := by
  induction n with
  | zero =>
    simp only [openVolume, c.later 0, ↓reduceIte, zero_lt_one, zero_add]
    exact (size 0 le_rfl).trans (by norm_num)
  | succ n ih =>
    have old := (c.monotone_due q (n+1) (Nat.le_succ n)).trans
      (ih (fun i hi => size i (Nat.le_succ_of_le hi)))
    rw [openVolume]
    dsimp only
    rw [ite_eq_left (c.later _)]
    split
    · linarith [size (n+1) le_rfl]
    · simpa using old

@[simp] theorem immediate :
    tomorrow.fill q = q := by
  funext n
  have free : tomorrow.openVolume q n n = 0 := by
    rw [account]
    exact Finset.sum_eq_zero fun i hi => ite_eq_right
      (not_lt_of_ge (show tomorrow.due i ≤ n from Finset.mem_range.mp hi))
  simp [fill, free]

/-- A finite absolute sum, expressed by bounded partial sums over ℚ. -/
def FiniteVolume (q : ℕ → ℚ) : Prop :=
  ∃ B, ∀ n, ∑ i ∈ Finset.range n, |q i| ≤ B

private theorem tail {q : ℕ → ℚ} (h : FiniteVolume q) {ε : ℚ} (pos : 0 < ε) :
    ∃ s, ∀ n ≥ s, ∑ i ∈ Finset.Ico s n, |q i| < ε := by
  obtain ⟨B, hb⟩ := h
  by_contra! bad
  have reach (k : ℕ) : ∃ n, k * ε ≤ ∑ i ∈ Finset.range n, |q i| := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨n, hn, gt⟩ := bad s
      rw [Finset.sum_Ico_eq_sub _ hn] at gt
      exact ⟨n, by push_cast; linarith⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (B/ε)
  obtain ⟨n, hn⟩ := reach k
  exact ((div_lt_iff₀ pos).mp hk).not_ge (hn.trans (hb n))

theorem FiniteVolume.vanish {q : ℕ → ℚ} (h : FiniteVolume q) {ε : ℚ} (pos : 0 < ε) :
    ∃ s, ∀ n ≥ s, |q n| < ε := by
  obtain ⟨s, hs⟩ := tail h pos
  refine ⟨s, fun n hn => lt_of_le_of_lt ?_ (hs (n+1) (Nat.le_succ_of_le hn))⟩
  exact Finset.single_le_sum (f := fun i => |q i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_Ico.mpr ⟨hn, Nat.lt_succ_self _⟩)

theorem eventually_fills (h : FiniteVolume (c.fill q)) :
    ∃ s, ∀ n ≥ s, c.fill q n = q n := by
  obtain ⟨s, hs⟩ := tail h zero_lt_one
  refine ⟨max s ((Finset.range s).sup c.due), fun n hn => ?_⟩
  obtain ⟨sn, last⟩ := max_le_iff.mp hn
  have small : c.openVolume q n n < 1 := by
    rw [account, ← Finset.sum_range_add_sum_Ico _ sn]
    have head (i : ℕ) (hi : i ∈ Finset.range s) :
        (if n < c.due i then |c.fill q i| else 0) = 0 :=
      ite_eq_right (not_lt_of_ge ((Finset.le_sup hi).trans last))
    rw [Finset.sum_eq_zero head, zero_add]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => by
      split <;> first | exact le_rfl | exact abs_nonneg _) (hs n sn)
  exact ite_eq_left small

theorem requested (h : FiniteVolume (c.fill q)) : FiniteVolume q := by
  obtain ⟨s, hs⟩ := c.eventually_fills q h
  obtain ⟨B, hb⟩ := h
  refine ⟨(∑ i ∈ Finset.range s, |q i|) + B, fun n => ?_⟩
  rcases le_total n s with le | le
  · have nn : 0 ≤ B := by simpa using hb 0
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
      (fun _ _ _ => abs_nonneg _)).trans (le_add_of_nonneg_right nn)
  rw [← Finset.sum_range_add_sum_Ico _ le]
  apply add_le_add le_rfl
  calc
    _ = ∑ i ∈ Finset.Ico s n, |c.fill q i| := Finset.sum_congr rfl
      fun i hi => congrArg abs (hs i (Finset.mem_Ico.mp hi).1).symm
    _ ≤ ∑ i ∈ Finset.range n, |c.fill q i| :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun _ _ _ => abs_nonneg _)
    _ ≤ B := hb n

end Delay

namespace Bits

open Delay

variable (D : Bits) (P : Prices) (q : ℕ → ℚ)

/-- A bound need only be checked on the diagonal prices. -/
def Priced (P : Prices) : Prop := ∀ i, 0 ≤ P i i ∧ P i i ≤ 1

/-- Profit in the surviving world per requested order. -/
def gain (i : ℕ) : ℚ := q i * (bitPayoff (D.answer P) i - P i i)

theorem filled_gain {i : ℕ} {r : ℚ} (edge : r * |q i| ≤ D.gain P q i) :
    r * |D.clock.fill q i| ≤ D.gain P (D.clock.fill q) i := by
  unfold gain Delay.fill
  split
  · exact edge
  · simp

/-- The entire loss can be charged to the outstanding positions. -/
theorem risk (N : ℕ) (hp : ∀ i ≤ N, 0 ≤ P i i ∧ P i i ≤ 1)
    (edge : ∀ i, 0 ≤ D.gain P q i) (w : World) (hw : w ∈ (D.stream P).atDay N) :
    -D.clock.openVolume q (N+1) N ≤ worldProfit P bitPayoff (D.clock.trader q) w N := by
  rw [account, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i hi
  simp only [dayProfit, trader, portfolioProfit_single]
  split
  next =>
    have price := hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have le : |bitPayoff w i - P i i| ≤ 1 := by
      unfold bitPayoff
      rw [abs_le]
      split <;> constructor <;> linarith
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) le
  next h =>
    have eq : bitPayoff w i = bitPayoff (D.answer P) i := by
      simp only [bitPayoff, hw i (le_of_not_gt h)]
    rw [eq, neg_zero]
    simpa only [zero_mul, gain] using
      D.filled_gain P q (r := 0) (i := i) (by simpa using edge i)

/-- If a protected strategy requests at most one share and makes a fixed
positive gain per share on the surviving world, then *all* requested
volume is finite, including what had to be skipped. -/
theorem volume (hp : Priced P) (size : ∀ i, |q i| ≤ 1) {r : ℚ} (pos : 0 < r)
    (edge : ∀ i, r * |q i| ≤ D.gain P q i)
    (safe : ¬ ExploitsStream (D.stream P) bitPayoff P (D.clock.trader q)) :
    FiniteVolume q := by
  have nn (i : ℕ) : 0 ≤ D.gain P q i :=
    (mul_nonneg pos.le (abs_nonneg _)).trans (edge i)
  have low : BoundedBelowStream (D.stream P) bitPayoff P (D.clock.trader q) :=
    ⟨2, fun n w hw =>
      (neg_le_neg (D.clock.reserve q n (fun i _ => size i))).trans
        (D.risk P q n (fun i _ => hp i) nn w hw)⟩
  have upper : ¬ UnboundedAboveStream (D.stream P) bitPayoff P (D.clock.trader q) :=
    fun high => safe ⟨low, high⟩
  unfold UnboundedAboveStream at upper
  push Not at upper
  obtain ⟨B, hb⟩ := upper
  apply D.clock.requested
  refine ⟨max B 0 / r, fun n => ?_⟩
  rw [le_div_iff₀ pos, mul_comm, Finset.mul_sum]
  cases n with
  | zero => simp
  | succ n =>
    refine le_trans ?_ ((hb n _ (D.survives P n)).trans (le_max_left _ _))
    apply Finset.sum_le_sum
    intro i _
    rw [dayProfit, trader, portfolioProfit_single]
    exact D.filled_gain P q (edge i)

end Bits

end Rati.LogicalInduction.Endogenous
