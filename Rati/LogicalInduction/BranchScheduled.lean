/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchWindows

/-!
# Causal exploitation at scheduled dates

Open one order at each selected date. Keep the evidence moving in the
chosen direction until the next selected date. This banks at least half
the selected gap, with at most one order still at risk. The bound holds
in every live world at every date. The date after which profits exceed a
given target depends only on the schedule and the error guarantees.
-/

namespace Rati.LogicalInduction.Branching.Display

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {S : ℕ → R} {P : Market Unit R} {k n j : ℕ} {w : R} {δ : ℕ → R} {a : ℕ → ℕ}

namespace Scheduled

/-- Number of completed blocks at date `n`. Before the first trade this is zero. -/
def completed (a : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => a k ≤ n) n

theorem completed_eq (ha : StrictMono a) (start : a k ≤ n) (stop : n < a (k + 1)) :
    completed a n = k := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(ha.id_le k).trans start, fun _ => start, ?_⟩
  exact fun _ lt _ => (stop.trans_le (ha.monotone lt)).not_ge

theorem le_completed (ha : StrictMono a) (start : a k ≤ n) : k ≤ completed a n :=
  le_of_not_gt fun lt =>
    Nat.findGreatest_is_greatest (P := fun i => a i ≤ n) lt ((ha.id_le k).trans start) start

theorem in_block (ha : StrictMono a) (start : a 0 ≤ n) :
    a (completed a n) ≤ n ∧ n < a (completed a n + 1) :=
  ⟨Nat.findGreatest_spec (P := fun i => a i ≤ n) (Nat.zero_le n) start,
    lt_of_not_ge fun le => Nat.not_succ_le_self _ (le_completed ha le)⟩

/-- Use today's display before trading starts. In an active block, use
only the display on its opening date. -/
private def readAt (a : ℕ → ℕ) (n : ℕ) := min n (a (completed a n))

private def direction (a : ℕ → ℕ) (S : ℕ → R) : Rule Bool :=
  fun x n => decide (S (readAt a n) < center R x (readAt a n))

omit [IsStrictOrderedRing R] in
private theorem direction_online (a : ℕ → ℕ) (S : ℕ → R) : Online (direction a S) := by
  intro x y n h
  unfold direction
  rw [center_online R x y (readAt a n) (h.mono (min_le_left ..))]

/-- Generate evidence causally from the displayed tape. -/
def path (a : ℕ → ℕ) (S : ℕ → R) : Path :=
  rollout (direction a S) (fun _ => false) 0

omit [IsStrictOrderedRing R] in
private theorem path_eq (a : ℕ → ℕ) (S : ℕ → R) (n : ℕ) :
    path a S n = decide (S (readAt a n) < center R (path a S) (readAt a n)) :=
  rollout_follows (direction_online a S) _ (Nat.zero_le n)

omit [IsStrictOrderedRing R] in
theorem path_causal (a : ℕ → ℕ) : Causal (path (R := R) a) := by
  intro S T n eq
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have le : readAt a n ≤ n := min_le_left ..
    have same : Same (path a S) (path a T) (readAt a n) :=
      fun j hj => ih j (hj.trans_le le) (fun i hi => eq i ((hi.trans hj.le).trans le))
    rw [path_eq a S, path_eq a T, eq _ le, center_online R _ _ _ same]

/-- Open an order on selected dates only. -/
noncomputable def orders (a : ℕ → ℕ) (S : ℕ → R) : Trader Unit R :=
  fun n => if n = a (completed a n) then stake R (path a S n) n else 0

omit [IsStrictOrderedRing R] in
theorem orders_causal (a : ℕ → ℕ) : Causal (orders (R := R) a) := by
  intro S T n eq
  unfold orders
  rw [path_causal a S T n eq]

omit [IsStrictOrderedRing R] in
theorem side (ha : StrictMono a) (S : ℕ → R) (start : a k ≤ n) (stop : n < a (k + 1)) :
    path a S n = decide (S (a k) < center R (path a S) (a k)) := by
  rw [path_eq a S n, readAt, completed_eq ha start stop, min_eq_right start]

omit [IsStrictOrderedRing R] in
theorem opening (ha : StrictMono a) (S : ℕ → R) (k : ℕ) :
    path a S (a k) = decide (S (a k) < center R (path a S) (a k)) :=
  side ha S le_rfl (ha (Nat.lt_succ_self _))

omit [IsStrictOrderedRing R] in
private theorem repeat_bit (ha : StrictMono a) (S : ℕ → R) (k j : ℕ)
    (lt : j < a (k + 1) - a k) : path a S (a k + j) = path a S (a k) := by
  rw [side ha S (Nat.le_add_right (a k) j) (by omega), opening ha]

omit [IsStrictOrderedRing R] in
private theorem waiting (ha : StrictMono a) (le : n ≤ a 0) :
    ∑ i ∈ Finset.range n, dayProfit P payoff (orders a S) w i = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have lt := (Finset.mem_range.mp hi).trans_le (le.trans (ha.monotone
    (Nat.zero_le (completed a i))))
  simp [dayProfit, orders, lt.ne]

omit [IsStrictOrderedRing R] in
private theorem one_order (ha : StrictMono a) (pos : 0 < j) (le : j ≤ a (k + 1) - a k) :
    ∑ i ∈ Finset.range j, dayProfit P payoff (orders a S) w (a k + i) =
      portfolioProfit P payoff (stake R (path a S (a k)) (a k)) w (a k) := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr pos)]
  · simp [dayProfit, orders, completed_eq ha (k := k) le_rfl (ha (Nat.lt_succ_self _))]
  intro i hi ne
  have lt := (Finset.mem_range.mp hi).trans_le le
  have done := completed_eq ha (Nat.le_add_right (a k) i) (by omega)
  simp [dayProfit, orders, done, ne]

private theorem positive (ok : Schedule δ a) (k : ℕ) : 0 < gap δ (a k) := by
  have pos : (0 : R) < (5 / 3) * (1 / 4 : R) ^ (a (k + 1) - a k) := by positivity
  linarith [ok.2.1 k]

/-- Only the adverse side of the price on each opening date is relevant. -/
def Openings (δ : ℕ → R) (a : ℕ → ℕ) (S : ℕ → R) (P : Market Unit R) : Prop :=
  ∀ k, SideBound P (path a S) (a k) (path a S (a k)) (δ (a k))

theorem openings_of_matches (ha : StrictMono a) (close : Matches δ S P) :
    Openings δ a S P :=
  fun k => sideBound_of_close (close _) (opening ha S k)

namespace Openings

/-- Each completed trade earns at least half its gap in every surviving world. -/
theorem locked (ok : Schedule δ a) (close : Openings δ a S P)
    (live : w ∈ (stream R (path a S)).atDay (a (k + 1))) :
    gap δ (a k) / 2 ≤ portfolioProfit P payoff (stake R (path a S (a k)) (a k)) w (a k) := by
  have le := ok.1.monotone (Nat.le_succ k)
  refine le_trans ?_ ((close k).gain (repeat_bit ok.1 S k)
    (by rwa [Nat.add_sub_of_le le]))
  unfold margin
  linarith [ok.2.1 k, gap_eq (positive ok k)]

/-- Profit already locked in before the order at `a k`. -/
theorem bank (ok : Schedule δ a) (close : Openings δ a S P)
    (live : w ∈ (stream R (path a S)).atDay (a k)) :
    (∑ i ∈ Finset.range k, gap δ (a i)) / 2 ≤
      ∑ i ∈ Finset.range (a k), dayProfit P payoff (orders a S) w i := by
  induction k with
  | zero => simp [waiting ok.1 le_rfl]
  | succ k ih =>
    have lt := ok.1 (Nat.lt_succ_self k)
    have prev := (stream R (path a S)).anti lt.le live
    have decomp : a (k + 1) = a k + (a (k + 1) - a k) := (Nat.add_sub_of_le lt.le).symm
    rw [Finset.sum_range_succ, add_div, decomp, Finset.sum_range_add,
      one_order ok.1 (Nat.sub_pos_of_lt lt) le_rfl]
    exact add_le_add (ih prev) (locked ok close live)

/-- Before the next trade, the active order risks at most one plus the
error on its opening date, regardless of later display errors. -/
theorem profit_in_block (ok : Schedule δ a) (close : Openings δ a S P)
    (start : a k ≤ n) (stop : n < a (k + 1))
    (live : w ∈ (stream R (path a S)).atDay n) :
    (∑ i ∈ Finset.range k, gap δ (a i)) / 2 - (1 + δ (a k)) ≤
      worldProfit P payoff (orders a S) w n := by
  have prev := (stream R (path a S)).anti start live
  have risk := (close k).claim prev
  rw [worldProfit, show n + 1 = a k + (n + 1 - a k) by omega, Finset.sum_range_add,
    one_order ok.1 (by omega) (by omega), sub_eq_add_neg]
  exact add_le_add (bank ok close prev) risk

/-- A lower bound at every date, including the wait before the first trade. -/
theorem profit (ok : Schedule δ a) (close : Openings δ a S P)
    (live : w ∈ (stream R (path a S)).atDay n) :
    (∑ i ∈ Finset.range (completed a n), gap δ (a i)) / 2 - 5 / 3 ≤
      worldProfit P payoff (orders a S) w n := by
  rcases lt_or_ge n (a 0) with early | start
  · have eq : completed a n = 0 := by
      apply Nat.findGreatest_eq_zero_iff.mpr
      exact fun _ _ _ => (early.trans_le (ok.1.monotone (Nat.zero_le _))).not_ge
    rw [eq, worldProfit, waiting ok.1 early]
    norm_num
  obtain ⟨left, right⟩ := in_block ok.1 start
  have pos := positive ok (completed a n)
  refine le_trans ?_ (profit_in_block ok close left right live)
  linarith [gap_eq pos]

theorem floor (ok : Schedule δ a) (close : Openings δ a S P)
    (live : w ∈ (stream R (path a S)).atDay n) :
    -(5 / 3 : R) ≤ worldProfit P payoff (orders a S) w n := by
  have pos : 0 ≤ ∑ i ∈ Finset.range (completed a n), gap δ (a i) :=
    Finset.sum_nonneg fun _ _ => gap_nonneg _ _
  linarith [profit ok close live]

/-- One date works for every compatible display and market. The guarantee
then holds at all later dates, simultaneously in all surviving worlds. -/
theorem growth (ok : Schedule δ a) (B : R) :
    ∃ N, ∀ n ≥ N, ∀ S P, Openings δ a S P → ∀ w ∈ (stream R (path a S)).atDay n,
      B < worldProfit P payoff (orders a S) w n := by
  obtain ⟨k, large⟩ := ok.2.2 (2 * (B + 5 / 3))
  refine ⟨a k, fun n hn S P close w live => ?_⟩
  have sub := Finset.range_mono (le_completed ok.1 hn)
  have more : ∑ i ∈ Finset.range k, gap δ (a i) ≤
      ∑ i ∈ Finset.range (completed a n), gap δ (a i) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => gap_nonneg _ _
  linarith [profit ok close live]

theorem exploit (ok : Schedule δ a) (close : Openings δ a S P) :
    ExploitsStream (stream R (path a S)) payoff P (orders a S) := by
  refine ⟨⟨5 / 3, fun _ _ live => floor ok close live⟩, fun B => ?_⟩
  obtain ⟨N, after⟩ := growth ok B
  have live := possible R (path a S) N
  exact ⟨N, _, live, after N le_rfl S P close _ live⟩

end Openings

/-- The corresponding guarantees for a two-sided display. -/
theorem locked (ok : Schedule δ a) (close : Matches δ S P)
    (live : w ∈ (stream R (path a S)).atDay (a (k + 1))) :
    gap δ (a k) / 2 ≤ portfolioProfit P payoff (stake R (path a S (a k)) (a k)) w (a k) :=
  Openings.locked ok (openings_of_matches ok.1 close) live

theorem bank (ok : Schedule δ a) (close : Matches δ S P)
    (live : w ∈ (stream R (path a S)).atDay (a k)) :
    (∑ i ∈ Finset.range k, gap δ (a i)) / 2 ≤
      ∑ i ∈ Finset.range (a k), dayProfit P payoff (orders a S) w i :=
  Openings.bank ok (openings_of_matches ok.1 close) live

theorem profit_in_block (ok : Schedule δ a) (close : Matches δ S P)
    (start : a k ≤ n) (stop : n < a (k + 1))
    (live : w ∈ (stream R (path a S)).atDay n) :
    (∑ i ∈ Finset.range k, gap δ (a i)) / 2 - (1 + δ (a k)) ≤
      worldProfit P payoff (orders a S) w n :=
  Openings.profit_in_block ok (openings_of_matches ok.1 close) start stop live

theorem profit (ok : Schedule δ a) (close : Matches δ S P)
    (live : w ∈ (stream R (path a S)).atDay n) :
    (∑ i ∈ Finset.range (completed a n), gap δ (a i)) / 2 - 5 / 3 ≤
      worldProfit P payoff (orders a S) w n :=
  Openings.profit ok (openings_of_matches ok.1 close) live

theorem floor (ok : Schedule δ a) (close : Matches δ S P)
    (live : w ∈ (stream R (path a S)).atDay n) :
    -(5 / 3 : R) ≤ worldProfit P payoff (orders a S) w n :=
  Openings.floor ok (openings_of_matches ok.1 close) live

theorem growth (ok : Schedule δ a) (B : R) :
    ∃ N, ∀ n ≥ N, ∀ S P, Matches δ S P → ∀ w ∈ (stream R (path a S)).atDay n,
      B < worldProfit P payoff (orders a S) w n := by
  obtain ⟨N, late⟩ := Openings.growth ok B
  exact ⟨N, fun n hn S P close => late n hn S P (openings_of_matches ok.1 close)⟩

end Scheduled

/-- A public schedule of separated openings with unbounded total gap
suffices to force a causal exploit. -/
theorem forces_of_schedule (nn : ∀ i, 0 ≤ δ i) (ok : Schedule δ a) : ForcesAt δ := by
  refine ⟨nn, Scheduled.path a, Scheduled.orders a, Scheduled.path_causal a,
    Scheduled.orders_causal a, fun S P close => ?_⟩
  exact Scheduled.Openings.exploit ok (Scheduled.openings_of_matches ok.1 close)

end Rati.LogicalInduction.Branching.Display
