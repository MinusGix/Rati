/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadMixture
import Rati.LogicalInduction.EffectiveMovingPolicy

/-!
# Paying for a mixture once, at its first use

A schedule starts a fresh finite mixture at selected dates. Between
starts it removes expired worlds and adds no new ones. The budget
bounds just the total weight at the starts. The sum of the active
weights over all dates may be unbounded.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {Y X : Market Φ ℚ} {T : Trader Φ ℚ} {a : ℕ → ℚ} {pay : World → ℕ → ℚ}

open Moving

/-- Each replacement is paid for, while retaining the same list of
dated worlds for another day costs nothing. -/
structure Schedule (W : WorldStream World) where
  book : ℕ → Mixture W
  fee : ℕ → ℚ
  budget : FiniteCost fee
  first : (book 0).total ≤ fee 0
  step : ∀ n, book (n + 1) = book n ∨ (book (n + 1)).total ≤ fee (n + 1)

namespace Schedule

variable (z : Schedule W) {B : ℚ} {f d : ℕ → ℚ}

def Mixes (eval : World → Φ → ℚ) (X Y : Market Φ ℚ) : Prop :=
  ∀ n j, (1 + (z.book n).mass n) * Y n j = X n j + (z.book n).valueAt eval n j

variable {z}

theorem Mixes.value_eq (mix : z.Mixes eval X Y) (n : ℕ) (q : Portfolio Φ ℚ) :
    (1 + (z.book n).mass n) * value (Y n) q =
      value (X n) q + (z.book n).sum n (fun w => value (eval w) q) := by
  have eq : (1 + (z.book n).mass n) • Y n = X n + (z.book n).valueAt eval n :=
    funext (mix n)
  rw [← value_smul_left, eq, value_add_left, Mixture.value_eq]

theorem Mixes.day (mix : z.Mixes eval X Y) (n : ℕ) (w : World) :
    dayProfit Y eval T w n - dayProfit X eval T w n =
      -(z.book n).sum n (fun v => dayProfit Y eval T v n) := by
  simp only [dayProfit, profit_value, Mixture.sum_sub, Mixture.sum_const]
  linarith only [mix.value_eq n (T n)]

/-- The extra cash earned today by trading at the mixed prices
exactly consumes the corresponding drop in marked capital. -/
theorem Mixes.charge (mix : z.Mixes eval X Y) (T : Trader Φ ℚ) (f : ℕ → ℚ)
    (B : ℚ) (n : ℕ) (w : World) :
    dayProfit Y eval (weighted f T) w n - dayProfit X eval (weighted f T) w n +
      (z.book n).sum n (fun v => f n * (B + marks Y eval T n v)) =
      (z.book n).sum n (fun v => f n * (B + previous (marks Y eval T) n v)) := by
  have reprice (P : Market Φ ℚ) : dayProfit P eval (weighted f T) w n =
      f n * dayProfit P eval T w n := portfolioProfit_smul ..
  rw [reprice, reprice, ← mul_sub, mix.day]
  simp only [marks_eq Y eval T n, ← add_assoc B, mul_add, Mixture.sum_add, Mixture.sum_mul]
  ring

private theorem new_bound (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit Y eval T w n)
    (nn : 0 ≤ B) (small : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (total : FiniteCost d)
    (past : ∀ n, ∀ w ∈ W.atDay n,
      z.fee n * f n * (1 + previous (marks Y eval T) n w) ≤ d n)
    (n : ℕ) (fresh : (z.book n).total ≤ z.fee n) :
    (z.book n).sum n (fun v => f n * (B + previous (marks Y eval T) n v)) ≤
      B * z.fee n + d n := by
  have pos := z.budget.1 n
  have paid := add_nonneg (mul_nonneg nn pos) (total.1 n)
  apply le_trans _ (max_eq_right paid).le
  apply (z.book n).bound fresh
  · intro w hw
    refine mul_nonneg (small n).1 ?_
    cases n with
    | zero => simpa [previous] using nn
    | succ n =>
      simp only [previous, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, marks]
      linarith only [risk n w (W.anti (Nat.le_succ n) hw)]
  intro w hw
  linarith only [past n w hw, mul_nonneg pos (small n).1,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right pos (small n).2) nn]

theorem paid (mix : z.Mixes eval X Y)
    (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit Y eval T w n)
    (nn : 0 ≤ B) (small : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (down : Antitone f)
    (total : FiniteCost d)
    (past : ∀ n, ∀ w ∈ W.atDay n,
      z.fee n * f n * (1 + previous (marks Y eval T) n w) ≤ d n)
    (w : World) (n : ℕ) :
    worldProfit Y eval (weighted f T) w n - worldProfit X eval (weighted f T) w n ≤
      ∑ t ∈ range (n+1), (B * z.fee t + d t) := by
  let after := fun k v => f k * (B + marks Y eval T k v)
  let before := fun k v => f k * (B + previous (marks Y eval T) k v)
  have ok (k v) (hv : v ∈ W.atDay k) : 0 ≤ B + marks Y eval T k v := by
    unfold marks
    linarith only [risk k v hv]
  have reserve (k) : 0 ≤ (z.book k).sum k (after k) :=
    (z.book k).nonneg fun v hv => mul_nonneg (small k).1 (ok k v hv)
  have carry (k) : (z.book (k+1)).sum (k+1) (before (k+1)) ≤
      (z.book k).sum k (after k) + (B * z.fee (k+1) + d (k+1)) := by
    rcases z.step k with eq | fresh
    · rw [eq]
      apply le_trans _ (le_add_of_nonneg_right (add_nonneg (mul_nonneg nn (z.budget.1 _))
        (total.1 _)))
      apply le_trans _ ((z.book k).next (f := after k)
        (fun v hv => mul_nonneg (small k).1 (ok k v hv)))
      apply Mixture.mono
      intro v hv
      simp only [after, before, previous, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (down (Nat.le_succ _)) (ok k v (W.anti (Nat.le_succ _) hv))
    exact (new_bound risk nn small total past _ fresh).trans (le_add_of_nonneg_left (reserve k))
  apply le_trans (le_add_of_nonneg_right (reserve n))
  induction n with
  | zero =>
    rw [worldProfit_zero, worldProfit_zero, sum_range_one]
    exact (mix.charge T f B 0 w).trans_le (new_bound risk nn small total past 0 z.first)
  | succ n ih =>
    rw [worldProfit_succ, worldProfit_succ, sum_range_succ]
    have identity := mix.charge T f B (n+1) w
    dsimp only [after, before] at *
    linarith only [identity, ih, carry n]

/-- The same causal way to choose stakes works simultaneously for
all policies and markets. In particular the choice requires no view of
the policy's future instructions. -/
theorem uniform_transfer {U V : Market Φ ℚ → Market Φ ℚ}
    (bounded : ∀ j, ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b)
    (causal : Causal U) (mix : ∀ P, z.Mixes eval (V P) (U P)) :
    ∃ F : (ℕ → World → ℚ) → ℕ → ℚ,
      (∀ x y n, (∀ i < n, x i = y i) → F x n = F y n) ∧
      ∀ (p : Adaptive.Policy Φ) P, ExploitsStream W eval (U P) (p.toTrader P) →
        ExploitsStream W eval (V P) ((reduce eval U F p).toTrader P) := by
  obtain ⟨F, past, works⟩ := stake_exists W z.budget
  refine ⟨F, past, fun p P exploit => ?_⟩
  rw [reduce_eq eval causal past]
  obtain ⟨unit, down, ⟨d, total, control⟩, peaks⟩ :=
    works _ (marks_bounded bounded (U P) (p.toTrader P))
  have small (n) := And.intro (unit n).1.le (unit n).2
  obtain ⟨b, loss⟩ := exploit.1
  have risk (n w) (hw : w ∈ W.atDay n) : -|b| ≤ worldProfit (U P) eval (p.toTrader P) w n :=
    (neg_le_neg (le_abs_self _)).trans (loss n w hw)
  have big := preserves (abs_nonneg b) risk small down (peaks exploit.2)
  obtain ⟨L, cap⟩ := ((z.budget.scale (abs_nonneg b)).add total).2
  exact Reader.exploits_of_gap (M := L) big fun n w _ =>
    (paid (mix P) risk (abs_nonneg b) small down total control w n).trans (cap _)

/-- A single policy on the old market inherits exploitation of the
mixed market. No bound is imposed on how long a mixture is retained. -/
theorem transfer {U V : Market Φ ℚ → Market Φ ℚ}
    (bounded : ∀ j, ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b)
    (causal : Causal U) (mix : ∀ P, z.Mixes eval (V P) (U P))
    (p : Adaptive.Policy Φ) :
    ∃ q : Adaptive.Policy Φ, ∀ P, ExploitsStream W eval (U P) (p.toTrader P) →
      ExploitsStream W eval (V P) (q.toTrader P) := by
  obtain ⟨F, _, works⟩ := uniform_transfer bounded causal mix
  exact ⟨reduce eval U F p, works p⟩

end Schedule

end Rati.LogicalInduction.Universal.Effective.Load
