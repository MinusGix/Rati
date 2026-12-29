/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffSolvency
import Rati.LogicalInduction.EffectiveHandoffCriterion

/-!
# Exact effect of a single extra advance calendar

Every countable family of fixed finite horizons can be protected.
Add one reference reader with calendar h. Then protection holds
exactly when the number of days ahead reachable by that reader is
bounded. Even one private digit per reader is enough for necessity.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)
variable {w : State} {p : Person}

/-- Pointwise upper bounds on all possible marks would bound both main
accounts uniformly and each helper on just its own stage. -/
theorem winner (prices : UnitPrices P) :
    ∃ p, ExploitsStream stream payout P (run many p P) := by
  by_contra! none
  have capped (p : Person) : ¬ UnboundedAboveStream stream payout P (run many p P) :=
    fun large => none p ⟨⟨1, fun _ _ live => solvent many prices p live⟩, large⟩
  unfold UnboundedAboveStream at capped
  push Not at capped
  choose M ceiling using capped
  let C (p : Person) := 1 + max 0 (M p)
  have pos (p) : 0 < C p := add_pos_of_pos_of_nonneg one_pos (le_max_left ..)
  have cap (p : Person) (n : ℕ) (w : State) (live : w ∈ stream.atDay n) :
      balance many P (n + 1) w p ≤ C p := by
    rw [started]
    exact add_le_add le_rfl ((ceiling p n w live).trans (le_max_right ..))
  have old (p : Person) (n : ℕ) : balance many P n all p ≤ C p := by
    cases n with
    | zero =>
      rw [before many p all (Nat.zero_le _)]
      exact le_add_of_nonneg_right (le_max_left ..)
    | succ i => exact cap p i all (all_live i)
  let B := max (C .lead) (C .current)
  have bp : 0 < B := (pos .lead).trans_le (le_max_left ..)
  have book (r : ℕ) := opening many prices (r := r) (all_live _)
  have left (r) : (play many P r).money.gross .left ≤ B :=
    (book r).lead.symm.trans_le ((old .lead _).trans (le_max_left ..))
  have right (r) : (play many P r).money.gross .right ≤ B :=
    (book r).current.symm.trans_le ((old .current _).trans (le_max_right ..))
  let d := 1 / (64 * (1 + 2 * B))
  have dp : 0 < d := by unfold d; positivity
  refine impossible many prices (B := max B (B / d))
    (fun r => (left r).trans (le_max_left ..)) (fun r => (right r).trans (le_max_left ..)) ?_ ?_
  · intro r up
    let q := play many P r
    obtain ⟨p, principal, mark⟩ := peak many prices up
    have core : p.role ≠ .aux := by rcases principal with rfl | rfl <;> decide
    have top : C p ≤ B := by
      rcases principal with rfl | rfl
      · exact le_max_left ..
      exact le_max_right ..
    have low : d ≤ q.money.scale p.role := (good many prices r).scale_low (left r) (right r) _ core
    apply le_trans _ (le_max_right ..)
    rw [le_div_iff₀' dp]
    exact (mul_le_mul_of_nonneg_right low (stake_pos _).le).trans
      (mark.trans ((cap p _ _ (Relay.downturn_live _)).trans top))
  intro k
  refine ⟨C (.helper k), pos _, fun r eq => ?_⟩
  subst k
  exact (book r).active.symm.trans_le (old _ _)

noncomputable def bits (today : ∀ n, n ≤ h n) (p : Person) : Mixed.Bits (p.calendar h) :=
  ⟨policy many p, listed many p today⟩

theorem bits_run (today : ∀ n, n ≤ h n) (p : Person) (P : Prices) :
    (bits many today p).run id p.side P = run many p P := rfl

include many

/-- The floor is shared across the entire countable family. There is
no assumption of a common ceiling on those who fail to exploit. -/
theorem attack (today : ∀ n, n ≤ h n) :
    ∃ family : (p : Person) → Mixed.Bits (p.calendar h),
      ∀ P : Prices, UnitPrices P →
        (∀ p n w, w ∈ stream.atDay n →
          -1 ≤ worldProfit P payout ((family p).run id p.side P) w n) ∧
        ∃ p, ExploitsStream stream payout P ((family p).run id p.side P) := by
  refine ⟨bits many today, fun P prices => ?_⟩
  simp only [bits_run]
  exact ⟨fun p _ _ live => solvent many prices p live, winner many prices⟩

theorem defeat (today : ∀ n, n ≤ h n) : Defeat h := by
  obtain ⟨family, play⟩ := attack many today
  exact ⟨family, fun P prices => (play P prices).2⟩

omit many

theorem protects_iff (today : ∀ n, n ≤ h n) : Protects h ↔ Limited h := by
  refine ⟨fun safe => ?_, protects_of_limited⟩
  by_contra wide
  exact (defeat (long_iff.mpr wide) today).impossible safe

theorem defeat_iff (today : ∀ n, n ≤ h n) : Defeat h ↔ ¬ Limited h :=
  ⟨fun win lim => win.impossible (protects_of_limited lim), fun wide =>
    defeat (long_iff.mpr wide) today⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
