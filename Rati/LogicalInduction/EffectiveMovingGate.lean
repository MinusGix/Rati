/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMovingGateStep

/-!
# One conditional policy exploits every market without windows

Stages are indexed by the number of past short sales. Before reaching
a fixed target there can only have been finitely many such sales.
Until then, revenue from purchases dominates a single sequence of
daily floors, except for at most one unit per sale day. The unbounded
total of those floors supplies a deadline independent of the market.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Adaptive (Policy)
open Diagonal Diagonal.Game OpenFrontier Finset

variable {σ : Type*} {s : ℕ → ℚ → σ}

namespace Gate

noncomputable section

variable (s)

/-- Choose all the gaps before the game begins. -/
def step (k n : ℕ) : Step s k n := Classical.choice (step_exists s k n)

/-- The stage only advances on a sale. All other dates buy or skip. -/
def sales : List ℚ → ℕ
  | [] => 0
  | d :: xs =>
      let k := sales xs
      if (step s k xs.length).order d < 0 then k + 1 else k

def rule : Rule := fun xs d => (step s (sales s xs) xs.length).order d

/-- Allow up to `B` per sale for the purchase floor missed on that date.
The true capital also keeps one unit plus the unused geometric reserve. -/
theorem progress (xs : List ℚ) (p : ℕ → ℚ) (B : ℚ) (cap : ∀ n, p n ≤ B)
    (lower : ∀ k ≤ sales s xs, ∀ n, p n ≤ floor s k n) :
    1 + (1 / 2 : ℚ) ^ sales s xs + ∑ i ∈ range xs.length, p i ≤
      capital 2 (rule s) xs + sales s xs * B := by
  induction xs with
  | nil => norm_num [sales, capital]
  | cons d xs ih =>
    have fewer : sales s xs ≤ sales s (d :: xs) := by
      simp only [sales]
      split <;> omega
    have before := ih fun k hk => lower k (hk.trans fewer)
    by_cases sale : (step s (sales s xs) xs.length).order d < 0
    · have cost := ((step s (sales s xs) xs.length).sell d sale).2
      rw [pow_succ] at cost
      simp only [sales, capital, rule, ite_eq_left sale, List.length_cons, Nat.cast_succ,
        sum_range_succ, pow_succ]
      linarith only [before, cost, cap xs.length]
    · have earn := ((step s (sales s xs) xs.length).buy d (le_of_not_gt sale)).2
      have gain := (lower _ fewer _).trans earn
      simp only [sales, capital, rule, ite_eq_right sale, List.length_cons, sum_range_succ]
      linarith only [before, gain]

theorem reserve (xs : List ℚ) : 1 ≤ capital 2 (rule s) xs := by
  have h := progress s xs (fun _ => 0) 0 (fun _ => le_rfl) (fun k _ => floor_nn s k)
  simp only [sum_const_zero, mul_zero, add_zero] at h
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

/-- Both settlements are solvent even outside the unit price interval. -/
theorem nonnegative (xs : List ℚ) (d : ℚ) :
    0 ≤ capital 2 (rule s) (d :: xs) ∧ 0 ≤ branch 2 (rule s) xs d := by
  have keep := reserve s (d :: xs)
  refine ⟨zero_le_one.trans keep, sub_nonneg.mpr (le_trans ?_ keep)⟩
  rcases le_total 0 (rule s xs d) with nn | neg
  · exact ((step s (sales s xs) xs.length).buy d nn).1
  exact neg.trans zero_le_one

theorem solvent : Solvent 2 (rule s) :=
  ⟨by norm_num, fun xs _ d _ _ => nonnegative s xs d⟩

/-- The false settlement at the last sale bounds the sale count. -/
theorem sales_below {xs : List ℚ} {H : ℚ} (low : Below 2 (rule s) H xs) :
    (sales s xs : ℚ) + 1 < H := by
  induction xs with
  | nil =>
    rw [Below] at low
    simp only [sales, Nat.cast_zero]
    linarith
  | cons d xs ih =>
    rw [Below] at low
    by_cases sale : (step s (sales s xs) xs.length).order d < 0
    · have size := ((step s (sales s xs) xs.length).sell d sale).1
      have last := low.2.2
      simp only [branch, rule, size] at last
      simp only [sales, ite_eq_left sale, Nat.cast_succ]
      linarith only [last, reserve s (d :: xs)]
    · simpa only [sales, ite_eq_right sale] using ih low.1

/-- The unused reserve covers the purchase floors missed on sale days.
Using the floor at stage `m` accounts for every earlier stage as well. -/
theorem revenue (xs : List ℚ) {m : ℕ} (le : sales s xs ≤ m) :
    1 + ∑ n ∈ range xs.length, floor s m n ≤ capital 2 (rule s) xs := by
  have income := progress s xs (floor s m) (Signal.limit m) (floor_limit s m)
    (fun k hk n => floor_anti s n (hk.trans le))
  have enough : (sales s xs : ℚ) * Signal.limit m ≤ (1 / 2 : ℚ) ^ sales s xs := calc
    _ ≤ ((m : ℚ) + 1) * Signal.limit m := by
      apply mul_le_mul_of_nonneg_right _ (limit_unit m).1.le
      exact (Nat.cast_le.mpr le).trans (le_add_of_nonneg_right zero_le_one)
    _ = (1 / 2 : ℚ) ^ (m + 1) := mul_div_cancel₀ _ (by positivity : (m : ℚ) + 1 ≠ 0)
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le.trans (Nat.le_succ m))
  linarith only [income, enough]

/-- A deadline for every rational history of the given length. -/
theorem deadline {H : ℚ} {m N : ℕ} (large : H ≤ (m : ℚ) + 1)
    (due : H - 1 ≤ ∑ n ∈ range N, floor s m n)
    (xs : List ℚ) (len : xs.length = N) : ¬ Below 2 (rule s) H xs := by
  intro low
  have le : sales s xs ≤ m := Nat.cast_le (α := ℚ) |>.mp (by linarith [sales_below s low])
  have earn := revenue s xs le
  rw [len] at earn
  have cash : capital 2 (rule s) xs < H := by
    cases xs with
    | nil => exact low
    | cons d xs => rw [Below] at low; exact low.2.1
  linarith only [due, earn, cash]

variable {s}

theorem grows (lack : ¬ Windows s) (H : ℚ) :
    ∃ N, ∀ xs : List ℚ, xs.length = N → ¬ Below 2 (rule s) H xs := by
  obtain ⟨m, big⟩ := exists_nat_gt H
  obtain ⟨N, due⟩ := large_sum lack m (H - 1)
  exact ⟨N, deadline s (by linarith) due⟩

variable (s)

/-- Recover the sale count using the strictly preceding price vectors. -/
def stage (n : ℕ) (h : Fin n → ℕ → ℚ) : ℕ :=
  sales s (history (fun i => if early : i < n then h ⟨i, early⟩ else 0) n)

theorem stage_eq (P : Market ℕ ℚ) (n : ℕ) :
    stage s n (fun i => P i.val) = sales s (history P n) := by
  apply congrArg (sales s)
  exact history_congr fun i hi => by simp [hi]

/-- Today's answer selects the feature for this stage and date. -/
def policy (b : σ) : Policy ℕ where
  day n h := ⟨[(n, (step s (stage s n h) n).feature b)]⟩
  causal n h := by
    simpa [DayStrategy.rank] using (step s (stage s n h) n).rank b

theorem execute_policy (P : Market ℕ ℚ) : execute s id (policy s) P = Game.trade (rule s) P := by
  funext n
  simp only [execute, policy, Policy.toTrader, id_eq, DayStrategy.toPortfolio, List.foldr_cons,
    List.foldr_nil, add_zero]
  rw [stage_eq s P n]
  have eq := (step s (sales s (history P n)) n).eval P
  simp only [Game.trade, Diagonal.orders, quantity, rule]
  rw [history_length]
  exact congrArg (Finsupp.single n) eq

theorem diagonal (P : Market ℕ ℚ) (n : ℕ) :
    ∃ a : ℚ, execute s id (policy s) P n = Finsupp.single n a := by
  rw [execute_policy]
  exact ⟨_, rfl⟩

/-- Two units cover losses in all plausible worlds on every market. -/
theorem risk (P : Market ℕ ℚ) (n : ℕ) :
    ∀ w ∈ bits.atDay n, -2 ≤ worldProfit P bitPayoff (execute s id (policy s) P) w n := by
  rw [execute_policy]
  simp only [neg_le_iff_add_nonneg']
  apply (marks_at 2 (rule s) P n (0 ≤ ·)).mpr
  rw [history]
  exact nonnegative s _ _

variable {s}

/-- One deadline for every price path, including arbitrary negative quotes. -/
theorem witness (lack : ¬ Windows s) {H : ℚ} (above : 2 < H) :
    ∃ N, ∀ P : Market ℕ ℚ, ∃ n < N, ∃ w ∈ bits.atDay n,
      H ≤ 2 + worldProfit P bitPayoff (execute s id (policy s) P) w n := by
  obtain ⟨N, hit⟩ := grows lack H
  refine ⟨N, fun P => ?_⟩
  rw [execute_policy]
  by_contra! low
  exact hit _ (history_length P N) ((below_history_iff 2 (rule s) H P N).mpr ⟨above, low⟩)

theorem exploits (lack : ¬ Windows s) (P : Market ℕ ℚ) :
    ExploitsStream bits bitPayoff P (execute s id (policy s) P) := by
  refine ⟨⟨2, risk s P⟩, fun M => ?_⟩
  obtain ⟨N, pay⟩ := witness lack (H := max 0 M + 3) (by linarith [le_max_left (0 : ℚ) M])
  obtain ⟨n, _, w, hw, big⟩ := pay P
  exact ⟨n, w, hw, by linarith [le_max_right (0 : ℚ) M]⟩

end

end Gate

/-- No price bounds are necessary. When a discount is negative, an active
order is a profitable sale, and an idle order has zero cost. -/
theorem exploits_all_of_not_windows (lack : ¬ Windows s) :
    ∃ r : σ → Policy ℕ, (∀ P n, ∃ a : ℚ, execute s id r P n = Finsupp.single n a) ∧
      ∀ P : Market ℕ ℚ, ExploitsStream bits bitPayoff P (execute s id r P) :=
  ⟨Gate.policy s, Gate.diagonal s, Gate.exploits lack⟩

/-- The same conditional policy works in particular on every market
whose diagonal quotes are at most one. -/
theorem exploits_of_not_windows (lack : ¬ Windows s) :
    ∃ r : σ → Policy ℕ, (∀ P n, ∃ a : ℚ, execute s id r P n = Finsupp.single n a) ∧
      ∀ P : Market ℕ ℚ, (∀ n, P n n ≤ 1) →
        ExploitsStream bits bitPayoff P (execute s id r P) := by
  obtain ⟨r, diag, win⟩ := exploits_all_of_not_windows lack
  exact ⟨r, diag, fun P _ => win P⟩

end Rati.LogicalInduction.Universal.Effective.Moving
