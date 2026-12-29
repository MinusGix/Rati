/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderSweepOrders

/-!
# One computable sweep bounds the upside of eventually cheap holdings

At most one certificate can be opened on a given day. Its downside is
at most one. All other losses are covered by a geometric budget of one.
Consequently safety bounds the profit at every opening with a single
constant, even though the trader never tests whether an upside exists.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} [Primcodable Φ] {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ}

namespace Sweep.Plan

variable (a : Plan W eval P) {w : World} {n : ℕ}

private theorem split_account (w : World) (n : ℕ) :
    worldProfit P eval a.pool w n =
      ∑ i ∈ range (n + 1), worldProfit P eval (play P (a.ticket i) (a.day i)) w n := by
  simp only [worldProfit, dayProfit, pool, sum_profit]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t ht => sum_subset (range_mono (mem_range.mp ht)) ?_
  intro i _ hi
  have later : t < i := le_of_not_gt (mt mem_range.mpr hi)
  rw [before (later.trans_le (a.inc.id_le i)), portfolioProfit_zero]

private noncomputable def balance (i : ℕ) (w : World) (n : ℕ) : ℚ :=
  blockRisk i + worldProfit P eval (play P (a.ticket i) (a.day i)) w n

private theorem budget (w : World) (n : ℕ) :
    ∑ i ∈ range (n + 1), a.balance i w n ≤ 1 + worldProfit P eval a.pool w n := by
  rw [a.split_account]
  simp only [balance, sum_add_distrib, blockRisk, Rati.Math.sum_half_pow_succ]
  exact add_le_add_left (sub_le_self _ (by positivity)) _

private theorem covered (i : ℕ) (hw : w ∈ W.atDay n) (off : a.day i ≠ n) :
    0 ≤ a.balance i w n :=
  neg_le_iff_add_nonneg'.mp (off_bound (a.valid i) (a.started i) (a.ready i) off hw)

/-- Every opening is paid for by the combined account and at most one
unit of earlier losses. -/
theorem dominates (i : ℕ) (hw : w ∈ W.atDay (a.day i)) :
    worldProfit P eval (play P (a.ticket i) (a.day i)) w (a.day i) ≤
      1 + worldProfit P eval a.pool w (a.day i) := by
  have mem : i ∈ range (a.day i + 1) := mem_range.mpr (Nat.lt_succ_of_le (a.inc.id_le i))
  refine le_trans ?_ (a.budget w (a.day i))
  rw [← sum_erase_add _ _ mem]
  refine (le_add_of_nonneg_left (blockRisk_pos (R := ℚ) i).le).trans
    (le_add_of_nonneg_left (sum_nonneg fun k hk => ?_))
  exact a.covered k hw (a.inc.injective.ne (mem_erase.mp hk).1)

/-- This fixed risk budget holds independently of the market's safety. -/
theorem risk (hw : w ∈ W.atDay n) : -2 ≤ worldProfit P eval a.pool w n := by
  by_cases hit : ∃ i, a.day i = n
  · obtain ⟨i, rfl⟩ := hit
    have low := opening_bound P (a.valid i) (a.started i) hw
    linarith only [low, a.dominates i hw]
  have nn := sum_nonneg (s := range (n + 1)) fun i _ =>
    a.covered i hw (fun eq => hit ⟨i, eq⟩)
  linarith only [nn, a.budget w n]

/-- Repetition of the certificate lets us select an opening after any
prescribed date without giving that date to the trading program. -/
theorem visit {q : Portfolio Φ ℚ} {m N : ℕ} {b : ℚ}
    (low : ∀ w ∈ W.atDay m, b ≤ value (eval w) q)
    (cheap : ∀ n ≥ N, value (P n) q ≤ b + 1 / 2) :
    ∃ n ≥ max m N, ∀ w ∈ W.atDay n,
      value (eval w) q - b ≤ worldProfit P eval a.pool w n + 3 / 2 := by
  obtain ⟨o, rfl⟩ := shares_surjective q
  let x : Ticket Φ := (m, o, b - 1 / 4)
  have cert : Certified W eval x := ⟨b, by dsimp [x]; linarith, low⟩
  obtain ⟨i, late, same⟩ := a.often x cert (max m N)
  have date := late.trans (a.inc.id_le i)
  have offer := cheap _ ((le_max_right ..).trans date)
  have buy : price P x (a.day i) ≤ x.2.2 + 1 := by
    change value (P (a.day i)) (shares o) ≤ b - 1 / 4 + 1
    linarith only [offer]
  refine ⟨_, date, fun w hw => ?_⟩
  have claim := a.dominates i hw
  rw [opening, same, ite_eq_left buy] at claim
  change value (eval w) (shares o) - value (P (a.day i)) (shares o) ≤ _ at claim
  linarith only [offer, claim]

end Sweep.Plan

/-- **Uniform bound from recognizable floors.** When a portfolio's price
eventually stays at most half a unit above its floor, all surviving
payoffs eventually obey a common bound above that floor. No lower bound
on prices or assumption of live worlds is needed. -/
theorem sweep (floors : Floors W eval) (comp : Computable₂ P)
    (safe : IsLogicalInductorStream W eval (schedules Φ) P) :
    ∃ K : ℚ, ∀ (q : Portfolio Φ ℚ) (b : ℚ) (m : ℕ),
      (∀ w ∈ W.atDay m, b ≤ value (eval w) q) →
      (∃ N, ∀ n ≥ N, value (P n) q ≤ b + 1 / 2) →
      ∃ n ≥ m, ∀ w ∈ W.atDay n, value (eval w) q - b ≤ K := by
  obtain ⟨a⟩ := Sweep.plan floors comp
  have bounded : ¬ UnboundedAboveStream W eval P a.pool :=
    fun big => safe _ (a.scheduled comp) ⟨⟨2, fun _ _ hw => a.risk hw⟩, big⟩
  unfold UnboundedAboveStream at bounded
  push Not at bounded
  obtain ⟨L, upper⟩ := bounded
  refine ⟨L + 3 / 2, ?_⟩
  rintro q b m low ⟨N, cheap⟩
  obtain ⟨n, late, high⟩ := a.visit low cheap
  exact ⟨n, (le_max_left ..).trans late, fun w hw =>
    (high w hw).trans (add_le_add_left (upper n w hw) _)⟩

end Rati.LogicalInduction.Universal.Effective
