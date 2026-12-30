/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoad

/-!
# Trading with unsettled and dependent losses

At each date scale only the purchases of the moving signal strategy
by the feasible stake. Keep the short sales unchanged. Feasibility
bounds the combined shortfall of all purchases in any live world,
even when no earlier payoff has been confirmed.

The resulting policy has two units of downside and a market-independent
deadline for each target whenever all weighted floors have unbounded
partial sums.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Adaptive (Policy)
open Diagonal Finset
open Moving.Gate (step sales stage stage_eq floor floor_nn floor_limit floor_anti limit_unit)

variable {σ World : Type*} {W : WorldStream World} {pay : World → ℕ → ℚ}
  {s : ℕ → ℚ → σ} {x : ℕ → ℚ}

namespace Gate

noncomputable section

/-- Scale the positive part of an order and preserve its negative part. -/
def adjust (z y : ℚ) : ℚ := y + (z - 1) * max y 0

theorem adjust_sell (z : ℚ) {y : ℚ} (neg : y < 0) : adjust z y = y := by
  simp [adjust, max_eq_right neg.le]

theorem adjust_buy (z : ℚ) {y : ℚ} (nn : 0 ≤ y) : adjust z y = z * y := by
  rw [adjust, max_eq_left nn]
  ring

def feature (z : ℚ) (e : ExpressibleFeature ℕ ℚ) : ExpressibleFeature ℕ ℚ :=
  .add e (.mul (.const (z - 1)) (.max e (.const 0)))

theorem feature_rank (z : ℚ) (e : ExpressibleFeature ℕ ℚ) : (feature z e).rank = e.rank := by
  simp [feature, ExpressibleFeature.rank]

theorem feature_eval (P : Market ℕ ℚ) (z : ℚ) (e : ExpressibleFeature ℕ ℚ) :
    (feature z e).eval P = adjust z (e.eval P) := rfl

variable (s x)

/-- The counter is computed before any scaling and only sees past prices. -/
def count (P : Market ℕ ℚ) (n : ℕ) : ℕ := sales s (Game.history P n)

def base (P : Market ℕ ℚ) (n : ℕ) : ℚ := (step s (count s P n) n).order (discount P n)

theorem count_next (P : Market ℕ ℚ) (n : ℕ) :
    count s P (n + 1) = if base s P n < 0 then count s P n + 1 else count s P n := by
  simp only [count, Game.history, sales, base]
  rw [Game.history_length]
  rfl

def size (P : Market ℕ ℚ) (n : ℕ) : ℚ := adjust (x n) (base s P n)

def policy (b : σ) : Policy ℕ where
  day n h := ⟨[(n, feature (x n) ((step s (stage s n h) n).feature b))]⟩
  causal n h := by
    simpa [DayStrategy.rank, feature_rank] using (step s (stage s n h) n).rank b

theorem execute_policy (P : Market ℕ ℚ) :
    Moving.execute s id (policy s x) P = orders (size s x P) := by
  funext n
  simp only [Moving.execute, policy, Policy.toTrader, id_eq, DayStrategy.toPortfolio,
    List.foldr_cons, List.foldr_nil, add_zero, feature_eval]
  rw [stage_eq s P n]
  exact congrArg (Finsupp.single n) (congrArg (adjust (x n)) ((step s (count s P n) n).eval P))

variable {x} (P : Market ℕ ℚ)

theorem size_le (nn : ∀ i, 0 ≤ x i) (n : ℕ) : size s x P n ≤ x n := by
  unfold size
  rcases lt_or_ge (base s P n) 0 with neg | pos
  · rw [adjust_sell _ neg]
    exact neg.le.trans (nn n)
  · rw [adjust_buy _ pos]
    exact mul_le_of_le_one_right (nn n) ((step s (count s P n) n).buy _ pos).1

theorem sale {n : ℕ} (neg : base s P n < 0) :
    size s x P n = -((count s P n : ℚ) + 1) ∧
      -((1 / 2 : ℚ) ^ (count s P n + 1)) ≤ size s x P n * discount P n := by
  rw [size, adjust_sell _ neg]
  exact (step s (count s P n) n).sell _ neg

/-- Account first at face value. The first term reserves the remaining
cost of all future sales. Each sale can also miss at most one purchase
of size one at the stage-`m` discount limit. -/
theorem progress (nn : ∀ i, 0 ≤ x i) (one : ∀ i, x i ≤ 1) (n : ℕ) {m : ℕ}
    (le : count s P n ≤ m) :
    (1 / 2 : ℚ) ^ count s P n + ∑ i ∈ range n, x i * floor s m i ≤
      1 + mark (discount P) (size s x P) n + count s P n * Signal.limit m := by
  induction n with
  | zero => simp [count, sales, Game.history, mark]
  | succ n ih =>
    have prev : count s P n ≤ m := by rw [count_next] at le; split at le <;> omega
    have old := ih prev
    have next : mark (discount P) (size s x P) (n + 1) =
        mark (discount P) (size s x P) n + size s x P n * discount P n :=
      sum_range_succ _ _
    rw [next, sum_range_succ, count_next]
    split
    · next neg =>
      have cost := (sale s P (x := x) neg).2
      have miss : x n * floor s m n ≤ Signal.limit m :=
        (mul_le_of_le_one_left (floor_nn s m n) (one n)).trans (floor_limit s m n)
      rw [pow_succ] at cost
      rw [pow_succ, Nat.cast_succ]
      linarith only [old, cost, miss]
    · next other =>
      have pos := le_of_not_gt other
      have earn := ((step s (count s P n) n).buy _ pos).2
      have gain := mul_le_mul_of_nonneg_left ((floor_anti s n prev).trans earn) (nn n)
      rw [size, adjust_buy _ pos, base]
      linarith only [old, gain]

/-- The unused sale reserve covers the missed purchases. -/
theorem face (h : OpenDays W pay) (stake : Feasible W pay x)
    (n : ℕ) {m : ℕ} (le : count s P n ≤ m) :
    ∑ i ∈ range n, x i * floor s m i ≤ 1 + mark (discount P) (size s x P) n := by
  have income := progress s P stake.1 (stake.le_one h) n le
  have enough : (count s P n : ℚ) * Signal.limit m ≤ (1 / 2 : ℚ) ^ count s P n := calc
    _ ≤ ((m : ℚ) + 1) * Signal.limit m := by
      apply mul_le_mul_of_nonneg_right _ (limit_unit m).1.le
      exact (Nat.cast_le.mpr le).trans (le_add_of_nonneg_right zero_le_one)
    _ = (1 / 2 : ℚ) ^ (m + 1) := mul_div_cancel₀ _ (by positivity : (m : ℚ) + 1 ≠ 0)
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le.trans (Nat.le_succ m))
  linarith only [income, enough]

/-- Subtract the joint shortfall of open claims. Keep today's unused
stake in the estimate, since a sale benefits when its claim pays zero. -/
theorem loss (h : OpenDays W pay) (stake : Feasible W pay x) {n : ℕ} {w : World}
    (hw : w ∈ W.atDay n) :
    mark (discount P) (size s x P) (n + 1) - 1 +
      (x n - size s x P n) * (1 - pay w n) ≤
      worldProfit P pay (Moving.execute s id (policy s x) P) w n := by
  have past : (∑ i ∈ range n, size s x P i * (1 - pay w i)) ≤
      ∑ i ∈ range n, x i * (1 - pay w i) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (size_le s P stake.1 i) ?_
    exact (h.loss hw (mem_range.mp hi).le).1
  have cap := stake.2 n w hw
  rw [sum_range_succ] at cap
  have eq : worldProfit P pay (Moving.execute s id (policy s x) P) w n =
      mark (discount P) (size s x P) (n + 1) -
        ∑ i ∈ range (n + 1), size s x P i * (1 - pay w i) := by
    rw [worldProfit, execute_policy, mark, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [dayProfit, orders, portfolioProfit_single, discount]
    ring
  rw [eq, sum_range_succ]
  linarith only [past, cap]

/-- Until the stage exceeds `m`, every live world realizes at least
the accumulated weighted floors at stage `m`, starting with two units. -/
theorem wealth (h : OpenDays W pay) (stake : Feasible W pay x)
    {n m : ℕ} {w : World} (hw : w ∈ W.atDay n) (le : count s P (n + 1) ≤ m) :
    ∑ i ∈ range (n + 1), x i * floor s m i ≤
      2 + worldProfit P pay (Moving.execute s id (policy s x) P) w n := by
  have bonus := mul_nonneg (sub_nonneg.mpr (size_le s P stake.1 n)) (h.loss hw le_rfl).1
  linarith only [face s P h stake _ le, loss s P h stake hw, bonus]

theorem total_nn (nn : ∀ i, 0 ≤ x i) (m N : ℕ) :
    0 ≤ ∑ i ∈ range N, x i * floor s m i :=
  sum_nonneg fun i _ => mul_nonneg (nn i) (floor_nn s m i)

theorem risk (h : OpenDays W pay) (stake : Feasible W pay x) (n : ℕ)
    (w : World) (hw : w ∈ W.atDay n) :
    -2 ≤ worldProfit P pay (Moving.execute s id (policy s x) P) w n :=
  neg_le_iff_add_nonneg'.mpr
    ((total_nn s stake.1 _ _).trans (wealth s P h stake hw le_rfl))

/-- The zero-payoff witness on a sale date realizes at least the size
of this sale, including any loss on earlier purchases. -/
theorem peak (h : OpenDays W pay) (stake : Feasible W pay x) {n : ℕ}
    (neg : base s P n < 0) :
    ∃ w ∈ W.atDay n, (count s P n : ℚ) + 1 ≤
      2 + worldProfit P pay (Moving.execute s id (policy s x) P) w n := by
  obtain ⟨w, hw, zero⟩ := h.zero n
  have paid := loss s P h stake hw
  rw [zero, sub_zero, mul_one, (sale s P neg).1] at paid
  have keep := (total_nn s stake.1 _ _).trans (face s P h stake (n + 1) le_rfl)
  exact ⟨w, hw, by linarith only [keep, paid, stake.1 n]⟩

/-- If the accumulated weighted floor at stage `m` exceeds `m`, then
either a sale already forced the target or the last mark does. -/
theorem deadline (h : OpenDays W pay) (stake : Feasible W pay x)
    {m N : ℕ} (due : (m : ℚ) < ∑ i ∈ range N, x i * floor s m i) :
    ∃ n < N, ∃ w ∈ W.atDay n, (m : ℚ) <
      2 + worldProfit P pay (Moving.execute s id (policy s x) P) w n := by
  by_contra! low
  have bound (t : ℕ) (le : t ≤ N) : count s P t ≤ m := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [count_next]
      split
      · next neg =>
        obtain ⟨w, hw, high⟩ := peak s P h stake neg
        exact_mod_cast high.trans (low n le w hw)
      exact ih (Nat.le_of_succ_le le)
  cases N with
  | zero => exact (Nat.cast_nonneg (α := ℚ) m).not_gt (by simpa using due)
  | succ n =>
    obtain ⟨w, hw, _⟩ := h.zero n
    exact (due.trans_le (wealth s P h stake hw (bound _ le_rfl))).not_ge
      (low n (Nat.lt_succ_self n) w hw)

variable {s}

/-- The same deadline works for all rational price paths. -/
theorem witness (h : OpenDays W pay) (stake : Feasible W pay x)
    (grow : ∀ k : ℕ, ∀ B : ℚ, ∃ n, B < ∑ i ∈ range n, x i * floor s k i) (M : ℚ) :
    ∃ N, ∀ P : Market ℕ ℚ, ∃ n < N, ∃ w ∈ W.atDay n,
      M < worldProfit P pay (Moving.execute s id (policy s x) P) w n := by
  obtain ⟨m, high⟩ := exists_nat_gt (M + 2)
  obtain ⟨N, due⟩ := grow m m
  refine ⟨N, fun P => ?_⟩
  obtain ⟨n, lt, w, hw, win⟩ := deadline s P h stake due
  exact ⟨n, lt, w, hw, by linarith only [high, win]⟩

end

end Gate

/-- The exploiting policy trades only the designated claim. This form
allows the same policy to be transferred to other claim types. -/
theorem exploits_diagonal (h : OpenDays W pay) (stake : Feasible W pay x)
    (grow : ∀ k : ℕ, ∀ B : ℚ, ∃ n, B < ∑ i ∈ range n, x i * Moving.Gate.floor s k i) :
    ∃ r : σ → Policy ℕ, (∀ P n, ∃ a : ℚ, Moving.execute s id r P n = Finsupp.single n a) ∧
      ∀ P : Market ℕ ℚ, ExploitsStream W pay P (Moving.execute s id r P) := by
  refine ⟨Gate.policy s x, ?_, fun P => ⟨⟨2, Gate.risk s P h stake⟩, fun M => ?_⟩⟩
  · intro P n
    rw [Gate.execute_policy]
    exact ⟨_, rfl⟩
  obtain ⟨N, win⟩ := Gate.witness h stake grow M
  obtain ⟨n, _, w, hw, large⟩ := win P
  exact ⟨n, w, hw, large⟩

/-- A common feasible stake with unbounded weighted floors gives a
single exploiting policy, without any requirement of later settlement. -/
theorem exploits (h : OpenDays W pay) (stake : Feasible W pay x)
    (grow : ∀ k : ℕ, ∀ B : ℚ, ∃ n, B < ∑ i ∈ range n, x i * Moving.Gate.floor s k i) :
    ∃ r : σ → Policy ℕ, ∀ P : Market ℕ ℚ, ExploitsStream W pay P (Moving.execute s id r P) := by
  obtain ⟨r, _, win⟩ := exploits_diagonal h stake grow
  exact ⟨r, win⟩

end Rati.LogicalInduction.Universal.Effective.Load
