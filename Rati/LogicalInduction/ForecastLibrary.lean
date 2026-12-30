/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastPanel
import Rati.LogicalInduction.ForecastLearner

/-!
# Competing with full trading programs and adaptive partitions

The learner knows a common evaluator. It is given neither the identity
of the successful trader nor its capital requirement. One order per
date suffices for the whole library.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

def champion (D : Family) : Desk := place (invest coin (learn (accounts D)))

theorem fast_champion {D : Family} (h : Uniform D) : Fast (champion D) :=
  fast_place (fast_invest fast_coin (fast_learn (uniform_accounts h)))

/-- A simultaneous finite-time bound on *every* mark of an arbitrary
funded desk, in units of the learner's opening capital. -/
theorem cover_mark {D : Family} {x : Path} {i k : ℕ} (ik : i ≤ k)
    (floor : ∀ n, ∀ w ∈ (live x).atDay n,
      -((k : ℚ) + 1) ≤ worldProfit (fair x) payoff (run (D i) x) w n)
    {n : ℕ} {w : Path} (hw : w ∈ (live x).atDay n) :
    ((k : ℚ) + 1) + worldProfit (fair x) payoff (run (D i) x) w n ≤
      2 * ((k + 1) * ((2 * 8^k) * capital coin (learn (accounts D)) (past x n))) := by
  apply (dominate floor hw).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((accounts_valid D).compete ik _) (by positivity))
    (by norm_num)

theorem champion_exploits {D : Family} {x : Path} {i : ℕ}
    (he : ExploitsStream (live x) payoff (fair x) (run (D i) x)) :
    ExploitsStream (live x) payoff (fair x) (run (champion D) x) := by
  obtain ⟨⟨B, hf⟩, hu⟩ := he
  obtain ⟨j, hj⟩ := exists_nat_gt B
  let k := max i j
  have hb : B ≤ (k : ℚ) + 1 := by
    have : (j : ℚ) ≤ k := Nat.cast_le.mpr (le_max_right ..)
    linarith
  have floor (n : ℕ) (w : Path) (hw : w ∈ (live x).atDay n) :
      -((k : ℚ) + 1) ≤ worldProfit (fair x) payoff (run (D i) x) w n :=
    (neg_le_neg hb).trans (hf n w hw)
  apply (trade_forecast (accounts_valid D).proper_learn).mpr
  intro M
  obtain ⟨n, w, hw, big⟩ := hu (2 * ((k + 1) * ((2 * 8^k) * M)))
  refine ⟨n, ?_⟩
  by_contra! small
  have upper := cover_mark (D := D) (i := i) (le_max_left i j) floor hw
  have cmp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small
      (by positivity : (0:ℚ) ≤ 2 * 8^k)) (by positivity : (0:ℚ) ≤ k+1))
    (by norm_num : (0:ℚ) ≤ 2)
  exact big.not_ge ((le_add_of_nonneg_left (by positivity : (0:ℚ) ≤ k+1)).trans
    (upper.trans cmp))

theorem tape_champion (p : Clock) {decode : Tape.Config → Orders} (hd : Fast decode) :
    ∃ U : Desk, Fast U ∧ ∀ F, TapeDesk p decode F → ∀ x,
      ExploitsStream (live x) payoff (fair x) (run F x) →
      ExploitsStream (live x) payoff (fair x) (run U x) := by
  refine ⟨_, fast_champion (uniform_tape p hd), ?_⟩
  intro F hF x
  obtain ⟨i, rfl⟩ := hF.represented
  exact champion_exploits (D := tapeFamily p decode) (i := i)

def experts (E : ℕ → Rule) : ArrayRule := fun _ i => capital coin (E i)

def train (E : ℕ → Rule) := learn (experts E)

variable {E : ℕ → Rule}

theorem valid_experts (h : ∀ i, Proper (E i)) : Valid (experts E) where
  fair _ i := capital_game coin_interior (h i)
  initial _ _ := capital_nil ..

theorem fast_train (h : Uniform E) : Fast (train E) :=
  fast_learn (d := experts E) (h.capital.atInputs (Fast.snd.comp Fast.fst) Fast.snd)

theorem proper_train (h : ∀ i, Proper (E i)) : Proper (train E) :=
  (valid_experts h).proper_learn

/-- At most 3i + 1 bits of extra log loss at every prefix,
including before index i is first evaluated. -/
theorem regret (h : ∀ i, Proper (E i)) (i : ℕ) (w : Word) :
    capital coin (E i) w ≤ 2^(3*i+1) * capital coin (train E) w := by
  rw [pow_succ, pow_mul, mul_comm _ (2:ℚ), show (2:ℚ)^3 = 8 by norm_num]
  exact (valid_experts h).compete (le_refl i) w

theorem train_wins (h : ∀ i, Proper (E i)) {i : ℕ} {x : Path}
    (win : Wins (capital coin (E i)) x) : Wins (capital coin (train E)) x :=
  (valid_experts h).transfer (le_refl i) win

open Routing in
theorem learn_partitions {S : ℕ → Router} {G : ℕ × ℕ → Rule}
    (hs : Uniform S) (hg : Uniform G) (good : ∀ z, Proper (G z)) :
    ∃ f : Rule, Fast f ∧ Proper f ∧ ∀ i w,
      capital coin (panel (S i) (fun j => G (i,j))) w ≤ 2^(3*i+1) * capital coin f w := by
  have h (i : ℕ) := proper_panel (S i) (fun j => good (i,j))
  exact ⟨_, fast_train (uniform_panel hs hg), proper_train h, regret h⟩

end Rati.LogicalInduction.Forecast
