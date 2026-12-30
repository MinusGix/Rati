/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreLog
import Rati.LogicalInduction.CompactScoreComputable
import Rati.LogicalInduction.CompactScoreNoncomputable

/-!
# A forecast for each of countably many subjects

Give each date t a subject and an occurrence number by unpairing
t. One subject's critic can buy the fresh claim, in proportion to
its discount. At most one critic acts on any date. Test the actual
order language on one price, then separate three asymptotic regimes.
-/

namespace LogicalScoreExamples

open Rati.LogicalInduction Compact Compact.Profile Compact.Score OpenFrontier
open Score.Logarithmic

def trial : Path := fun _ _ => 3 / 4

#guard (List.range 6).map Nat.unpair == [(0,0), (0,1), (1,0), (1,1), (0,2), (1,2)]
#guard (List.range 6).map (fun n => (feature (route 0) n).eval trial) ==
  [1/4, 1/4, 0, 0, 1/4, 0]
#guard total (route 0) trial 6 == 3/16

/-- The quarter unit limit is sharp even at a unit-interval price. -/
theorem tight :
    worldProfit (fun _ _ => (1 / 2 : ℚ)) bitPayoff
      (trader (route 0) (fun _ _ => 1 / 2)) (fun _ => false) 0 = -(1 / 4) := by
  have live : (fun _ => false) ∈ bits.atDay 0 := fun _ lt => (Nat.not_lt_zero _ lt).elim
  rw [trader_eq, Universal.Effective.Diagonal.profit _ _ _ live, settled]
  norm_num [total, error, position, route, Universal.Effective.Diagonal.discount]

theorem fast :
    ∀ P ∈ (band 3).allowed, Protects bits bitPayoff (tests route) P :=
  (all_safe (b := 3) (by decide)).mpr (by decide)

/-- The price on the fresh claim is in the open interval on every
date and converges uniformly to one over all allowed markets. -/
theorem improving :
    (∀ P ∈ (band 4).allowed, ∀ n, 0 < P n n ∧ P n n < 1) ∧
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ P ∈ (band 4).allowed, |P n n - 1| < ε :=
  ⟨fun _ hp => interior hp, fun _ pos => vanishes (by decide) pos⟩

/-- A sharp obstruction with a continuous formula of constant size.
Even a team using a different language of finite reads cannot work. -/
theorem critical :
    (∃ P ∈ (band 4).allowed, Protects bits bitPayoff (tests route) P) ∧
    ¬ Compress route (band 4).allowed :=
  ⟨(some_safe (by decide)).mpr (by decide),
    fun h => (by decide : ¬ (4 < 4 ∨ 16 ≤ 4))
      ((Logarithmic.compress_iff (by decide)).mp h)⟩

theorem slow :
    ¬ ∃ P ∈ (band 16).allowed, Protects bits bitPayoff (tests route) P :=
  fun h => (by decide : ¬ 16 < 16) ((some_safe (by decide)).mp h)

open scoped Universal.Groups.Program

/-- A score monitoring every date with unit weight provides a
simple effective certificate, whatever the remaining scores do. -/
theorem anchor {w : ℕ → ℕ → ℚ} (valid : Weights w) (top : ∀ t, w 0 t = 1) :
    Certificate w 1 (fun _ => 1) := by
  intro i
  refine ⟨by norm_num, fun x unit n => ?_⟩
  rw [Nat.cast_one, one_mul]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (unit t).1
  simpa [pool, top] using (valid i t).2

#guard (List.range 4).map (shares (fun _ => 1)) == [1/4, 1/8, 1/16, 1/32]

theorem anchored_blend {w : ℕ → ℕ → ℚ} (valid : Weights w) (top : ∀ t, w 0 t = 1) :
    ∃ a, Primrec a ∧ Positive a ∧ Exact w a :=
  (primitive_iff valid).mpr ⟨1, _, .const 1, anchor valid top⟩

/-- The same zero-price market passes every delayed score. Yet
every computable positive mixture exploits it. -/
theorem delay_gap :
    Protects bits bitPayoff (tests Delay.weights) (fun _ _ => 0) ∧
    ∀ a, Positive a → Computable a → ExploitsStream bits bitPayoff (fun _ _ => 0)
      (trader (blend a Delay.weights) (fun _ _ => 0)) := by
  have err : error (fun _ _ => 0) = fun _ => 1 := by
    funext t
    simp [error, Universal.Effective.Diagonal.discount]
  constructor
  · apply (family Delay.valid _).mpr
    rw [err]
    exact Delay.accepts_all fun _ => ⟨zero_le_one, le_rfl⟩
  intro a p alg
  by_contra no
  have cap := (safe (p.valid Delay.valid) _).mp no
  apply Delay.no_computable p alg
  simpa only [Score.Pass, err, mul_one] using cap

end LogicalScoreExamples
