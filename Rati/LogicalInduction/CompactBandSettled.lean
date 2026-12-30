/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandTransport

/-!
# Obstruction from prices on settled claims

Every earlier claim pays one in every current or later world. A trade
proportional to its pricing error therefore earns a square. At dates
where the permitted quotes stay a positive distance from one, scale
that square to earn at least the date itself. The choice of dates and
scales depends only on the menus.
-/

namespace Rati.LogicalInduction.Compact.Band

open Finset OpenFrontier
open Profile (Path Bits)
open Profile.Syntax (Code Feature)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)

/-- Eventually every already settled cell permits quotes arbitrarily close to one. -/
def Settled (D : Prices) : Prop :=
  ∃ m : ℕ, ∀ n ≥ m, ∀ j < n, ∀ δ : ℚ, 0 < δ → ∃ p ∈ D n j, |1 - p| ≤ δ

variable {D : Prices}

private def Gap (D : Prices) (n : ℕ) : Prop :=
  ∃ j < n, ∃ δ : ℚ, 0 < δ ∧ ∀ p ∈ D n j, δ < |1 - p|

private theorem row (D : Prices) (n : ℕ) :
    ∃ a : DayStrategy ℕ ℚ, a.rank ≤ n ∧
      ∀ (P : Path) (w : Bits), w ∈ bits.atDay n →
        let gain := portfolioProfit P bitPayoff (a.toPortfolio P) w n
        0 ≤ gain ∧ (Gap D n → Admits D P → (n : ℚ) ≤ gain) := by
  by_cases h : Gap D n
  · obtain ⟨j, hj, δ, pos, gap⟩ := h
    let x : Feature := .mul (.const ((n : ℚ) / δ ^ 2)) (.sub (.const 1) (.price n j))
    refine ⟨⟨[(j, x)]⟩, ?_, fun P w hw => ?_⟩
    · simp [DayStrategy.rank, x, ExpressibleFeature.rank]
    have eq : portfolioProfit P bitPayoff ((⟨[(j, x)]⟩ : DayStrategy ℕ ℚ).toPortfolio P) w n =
        (n : ℚ) / δ ^ 2 * (1 - P n j) ^ 2 := by
      simp [DayStrategy.toPortfolio, x, ExpressibleFeature.eval, bitPayoff, hw j hj,
        pow_two, mul_assoc]
    dsimp only
    rw [eq]
    refine ⟨by positivity, fun _ legal => ?_⟩
    have bound : δ ^ 2 ≤ (1 - P n j) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ pos.le (gap _ (legal n j)).le 2
    exact (div_mul_cancel₀ (n : ℚ) (pow_ne_zero 2 pos.ne')).symm.trans_le
      (mul_le_mul_of_nonneg_left bound (by positivity))
  exact ⟨⟨[]⟩, Nat.zero_le _, fun _ _ _ =>
    ⟨by simp [DayStrategy.toPortfolio], fun hit => (h hit).elim⟩⟩

/-- One trader never loses on any price path. On admitted paths it
permanently exceeds each threshold by a common date. -/
theorem stale_gain (bad : ¬ Settled D) :
    ∃ C : Code,
      (∀ (P : Path) n w, w ∈ bits.atDay n → 0 ≤ worldProfit P bitPayoff (C.toTrader P) w n) ∧
      ∀ B : ℚ, ∃ n : ℕ, ∀ P : Path, Admits D P → ∀ m ≥ n, ∀ w ∈ bits.atDay m,
        B < worldProfit P bitPayoff (C.toTrader P) w m := by
  choose a rank law using row D
  let C : Code := ⟨a, rank⟩
  have safe (P : Path) (n : ℕ) (w : Bits) (hw : w ∈ bits.atDay n) (j : ℕ)
      (hj : j ∈ range (n+1)) : 0 ≤ dayProfit P bitPayoff (C.toTrader P) w j :=
    (law j P w (bits.anti (Nat.le_of_lt_succ (mem_range.mp hj)) hw)).1
  refine ⟨C, fun P n w hw => sum_nonneg (safe P n w hw), fun B => ?_⟩
  unfold Settled at bad
  push Not at bad
  obtain ⟨k, hk⟩ := exists_nat_gt B
  obtain ⟨n, hn, gap⟩ := bad k
  refine ⟨n, fun P legal m hm w hw => ?_⟩
  have late : B < (n : ℚ) := hk.trans_le (by exact_mod_cast hn)
  have big : (n : ℚ) ≤ dayProfit P bitPayoff (C.toTrader P) w n :=
    (law n P w (bits.anti hm hw)).2 gap legal
  exact (late.trans_le big).trans_le <|
    single_le_sum (safe P m w hw) (mem_range.mpr (Nat.lt_succ_of_le hm))

theorem stale (bad : ¬ Settled D) :
    ∃ C : Code, Profile.Funded C.toTrader ∧
      ∀ B : ℚ, ∃ N : ℕ, ∀ P : Path, Admits D P → Peaks P (C.toTrader P) B N := by
  obtain ⟨C, safe, gain⟩ := stale_gain bad
  refine ⟨C, fun P n w hw => (by norm_num : (-1 : ℚ) ≤ 0).trans (safe P n w hw), fun B => ?_⟩
  obtain ⟨n, high⟩ := gain B
  exact ⟨n + 1, fun P legal => ⟨n, Nat.lt_succ_self _, fun _ => true,
    fun _ _ => rfl, high P legal n le_rfl _ (fun _ _ => rfl)⟩⟩

end Rati.LogicalInduction.Compact.Band
