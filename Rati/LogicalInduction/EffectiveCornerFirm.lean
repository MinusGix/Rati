/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveReplay
import Rati.LogicalInduction.EffectiveReaderPublish

/-!
# The budgeted firm on an arbitrary price path

The usual budgeted firm has bounded downside on every unit market.
An upper bound on its cumulative profits therefore suffices to rule out
exploitation by every enumerated strategy. The only claims the firm can
trade are those in the underlying orders, even if its computation reads
other prices.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

open Construction Existence

variable {Φ World : Type*} [DecidableEq Φ]
  {W : WorldStream World} {eval : World → Φ → ℚ}
  (fp : FiniteProjectionStream W eval) (e : ℕ → ExprStrategy Φ ℚ) (P : Market Φ ℚ)

noncomputable def firm : Trader Φ ℚ :=
  tradingFirmTrader (fun k => shiftTrader k ((e k).toTrader P))
    (fun k b => budgeterTrader fp (e k) k ((b + 1 : ℕ) : ℚ) P)
    (EfficiencyClass.l1Cutoff e)

theorem firm_day (hist : Market Φ ℚ) (n : ℕ) (past : ∀ d < n, hist d = P d) :
    firm fp e P n = tradingFirmDay fp e hist n (P n) :=
  tradingFirmTrader_eq_tradingFirmDay fp e P hist n past

theorem firm_support (n : ℕ) (j : Φ) (miss : ∀ i : ℕ, j ∉ ((e i).day n).tradedClaims) :
    firm fp e P n j = 0 := by
  have zero (i : ℕ) (Q : Market Φ ℚ) : ((e i).day n).toPortfolio Q j = 0 := by
    by_contra ne
    exact miss i (((e i).day n).toPortfolio_support_subset Q (Finsupp.mem_support_iff.mpr ne))
  rw [firm_day fp e P P n (fun _ _ => rfl)]
  simp [tradingFirmDay, Finsupp.finsetSum_apply, budgeterPort, zero]

theorem firm_causal {e f : ℕ → ExprStrategy Φ ℚ} {P Q : Market Φ ℚ} {n : ℕ}
    (replay : Adaptive.Replay e f n) (agree : ∀ d ≤ n, P d = Q d) :
    firm fp e P n = firm fp f Q n := by
  rw [firm_day fp e P P n (fun _ _ => rfl), firm_day fp f Q P n (fun d hd => agree d hd.le),
    agree n le_rfl, replay.firm]

variable (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
  (prices : Reader.UnitPrices P)

include unit prices

private theorem firm_spec :
    (∀ n, ∀ w ∈ W.atDay n, -3 ≤ worldProfit P eval (firm fp e P) w n) ∧
      ∀ k, ExploitsStream W eval P ((e k).toTrader P) →
        ExploitsStream W eval P (firm fp e P) := by
  let T := fun k => (e k).toTrader P
  let B := fun k b => budgeterTrader fp (e k) k ((b + 1 : ℕ) : ℚ) P
  let C := EfficiencyClass.l1Cutoff e
  have budget : ∀ k b, IsBudgeted W eval P ((b + 1 : ℕ) : ℚ) (shiftTrader k (T k)) (B k b) :=
    fun k _ => budgeter_isBudgeted fp (e k) k (by positivity) P
  have idle : ∀ k b n, n < k → B k b n = 0 :=
    fun k _ _ hn => budgeterTrader_zero_of_lt fp (e k) k _ P hn
  obtain ⟨cut, tail⟩ := EfficiencyClass.l1Cutoff_spec e prices unit B budget
  constructor
  · intro n w hw
    refine le_trans ?_ (tradingFirm_profit_bound T B C budget idle cut tail 0 0 n w hw)
    have low := (budget 0 0).bounded_below n w hw
    norm_num at low ⊢
    linarith only [low]
  intro k exploit
  let L := fun i => ((e k).day i).l1Bound
  have nn : ∀ i ∈ Finset.range k, 0 ≤ L i := fun i _ => ((e k).day i).l1Bound_nonneg
  refine tradingFirm_dominance T B C budget idle cut tail (k := k)
    (Finset.sum_nonneg nn) ?_ exploit
  intro i hi w hw
  exact ((e k).dayProfit_le_l1Bound P eval w i prices (unit w hw)).trans
    (Finset.single_le_sum nn (Finset.mem_range.mpr hi))

theorem firm_low (n : ℕ) (w : World) (hw : w ∈ W.atDay n) :
    -3 ≤ worldProfit P eval (firm fp e P) w n :=
  (firm_spec fp e P unit prices).1 n w hw

theorem firm_safe
    (bounded : ∃ H : ℚ, ∀ n, ∀ w ∈ W.atDay n, worldProfit P eval (firm fp e P) w n ≤ H) :
    IsLogicalInductorStream W eval (Set.range fun k => (e k).toTrader P) P := by
  obtain ⟨H, cap⟩ := bounded
  rintro _ ⟨k, rfl⟩ exploit
  obtain ⟨n, w, hw, gt⟩ := ((firm_spec fp e P unit prices).2 k exploit).2 H
  exact gt.not_ge (cap n w hw)

end Rati.LogicalInduction.Universal.Effective.Corner
