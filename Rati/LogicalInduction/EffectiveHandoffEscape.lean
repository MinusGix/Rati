/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffTheorem

/-!
# Profit ceilings for finite subfamilies

Every stage advance has a principal account witnessing its size. A common
ceiling on the two principals therefore limits the index of any helper
who can trade. Among those finitely many helpers one must exploit.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Reader
variable {h : ℕ → ℕ} {P : Prices} {B : ℚ} {K : ℕ}
variable (many : Long h)

/-- Each advance to stage `k` requires a gross mark of at least
`k / (64 * (1 + 2 * (1 + B)))` on one of the principals. -/
theorem stage_le (prices : UnitPrices P) (nn : 0 ≤ B)
    (cap : ∀ p : Person, p = .lead ∨ p = .current →
      ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ B)
    (r : ℕ) : ((play many P r).stage : ℚ) ≤ (1 + B) * (64 * (1 + 2 * (1 + B))) := by
  induction r with
  | zero =>
    change ((0 : ℕ) : ℚ) ≤ _
    rw [Nat.cast_zero]
    positivity
  | succ r ih =>
    unfold Block.stage
    rw [next_money, Account.close]
    by_cases up : (play many P r).advance P
    · let q := play many P r
      have old (p : Person) (core : p = .lead ∨ p = .current) (n : ℕ) :
          balance many P n all p ≤ 1 + B := by
        cases n with
        | zero =>
          rw [before many p all (Nat.zero_le _)]
          exact le_add_of_nonneg_right nn
        | succ i =>
          rw [started]
          exact add_le_add le_rfl (cap p core i _ (all_live i))
      have book := opening many prices (r := r) (all_live _)
      have left := book.lead.symm.trans_le (old _ (.inl rfl) _)
      have right := book.current.symm.trans_le (old _ (.inr rfl) _)
      obtain ⟨p, core, mark⟩ := peak many prices up
      have main : p.role ≠ .aux := by rcases core with rfl | rfl <;> decide
      have low := (good many prices r).scale_low left right _ main
      have bound := (mul_le_mul_of_nonneg_right low (Relay.stake_pos q.stage).le).trans
        (mark.trans ((started many P _ _ p).trans_le
          (add_le_add le_rfl (cap p core _ _ (Relay.downturn_live _)))))
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at bound
      simp only [ite_eq_left up, Nat.cast_add, Nat.cast_one]
      exact bound
    simp only [ite_eq_right up]
    exact ih

/-- Bounding both principals locates an exploiting helper in a finite
prefix determined solely by the bound. -/
theorem helper_winner (prices : UnitPrices P) (nn : 0 ≤ B)
    (cap : ∀ p : Person, p = .lead ∨ p = .current →
      ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ B) :
    ∃ k : ℕ, (k : ℚ) ≤ (1 + B) * (64 * (1 + 2 * (1 + B))) ∧
      ExploitsStream stream payout P (run many (.helper k) P) := by
  obtain ⟨p, win⟩ := winner many prices
  obtain ⟨n, w, live, gain⟩ := win.2 B
  cases p with
  | lead => exact (gain.not_ge (cap _ (.inl rfl) n w live)).elim
  | current => exact (gain.not_ge (cap _ (.inr rfl) n w live)).elim
  | helper k =>
    refine ⟨k, ?_, win⟩
    by_contra! high
    have off (i : ℕ) : dayProfit P payout (run many (.helper k) P) w i = 0 := by
      by_cases onDay : ∃ v, Active many P i v
      · obtain ⟨⟨r, j⟩, hi, rfl⟩ := onDay
        have ne : k ≠ (play many P r).stage := by
          rintro rfl
          exact high.not_ge (stage_le many prices nn cap r)
        exact missed many (by simp [Person.works, ne]) w hi
      exact idle many w onDay
    exact gain.not_ge ((Finset.sum_eq_zero (fun i _ => off i)).trans_le nn)

/-- Protecting the first `K` helpers forces a growing profit ceiling
even if only the two principals are subject to that ceiling. -/
theorem helper_bound (prices : UnitPrices P) (nn : 0 ≤ B)
    (cap : ∀ p : Person, p = .lead ∨ p = .current →
      ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ B)
    (safe : ∀ k < K, ¬ ExploitsStream stream payout P (run many (.helper k) P)) :
    (K : ℚ) ≤ (1 + B) * (64 * (1 + 2 * (1 + B))) := by
  obtain ⟨k, le, win⟩ := helper_winner many prices nn cap
  exact (Nat.cast_le.mpr (le_of_not_gt fun lt => safe k lt win)).trans le

/-- The same finite set defeats a proposed profit ceiling on every
long calendar and every unit market. -/
theorem finite_escape (B : ℚ) :
    ∃ S : Set Person, S.Finite ∧ ∀ {h : ℕ → ℕ} (many : Long h) (P : Prices), UnitPrices P →
      ∃ p ∈ S, ∃ n, ∃ w ∈ stream.atDay n, B < worldProfit P payout (run many p P) w n := by
  let C := max B 0
  obtain ⟨K, high⟩ := exists_nat_gt ((1 + C) * (64 * (1 + 2 * (1 + C))))
  refine ⟨_, (((Set.finite_Iio K).image Person.helper).insert .current).insert .lead,
    fun many P prices => ?_⟩
  by_contra! cap
  apply high.not_ge
  refine helper_bound many prices (le_max_right B 0) ?_ ?_
  · intro p core n w live
    exact (cap p (core.imp_right fun eq => .inl eq) n w live).trans (le_max_left ..)
  intro k lt win
  obtain ⟨n, w, live, gain⟩ := win.2 B
  exact gain.not_ge (cap _ (.inr (.inr ⟨k, lt, rfl⟩)) n w live)

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
