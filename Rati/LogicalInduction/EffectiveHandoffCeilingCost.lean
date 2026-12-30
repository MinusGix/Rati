/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffMinimal

/-!
# How large a ceiling does a proper subfamily need?

Look for the first helper missing from a roster containing both
principals. If its index is k, the best common ceiling grows as the
square root of k. Arbitrary later readers do not change this order.
Both estimates are uniform in the calendar.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State} {H : ℚ}
variable {S : Set Person} {B : ℚ}

def FirstGap (S : Set Person) (k : ℕ) : Prop :=
  .lead ∈ S ∧ .current ∈ S ∧ (∀ i < k, .helper i ∈ S) ∧ .helper k ∉ S

def Feasible (many : Long h) (S : Set Person) (B : ℚ) : Prop :=
  0 ≤ B ∧ ∃ P : Prices, UnitPrices P ∧ ∀ p ∈ S,
    ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ B

def feasibleUpper (k : ℕ) : ℚ := 2 * ((k.sqrt : ℚ) + 1)

theorem exists_gap (lead : .lead ∈ S) (current : .current ∈ S)
    (proper : S ≠ Set.univ) : ∃ k, FirstGap S k := by
  classical
  have ex : ∃ k, Person.helper k ∉ S := by
    by_contra! all
    apply proper
    apply Set.eq_univ_of_forall
    rintro (_ | _ | k)
    · exact lead
    · exact current
    exact all k
  exact ⟨Nat.find ex, lead, current, fun _ hi => not_not.mp (Nat.find_min ex hi),
    Nat.find_spec ex⟩

theorem FirstGap.upper (gap : FirstGap S k) (many : Long h)
    (hp : 1 ≤ H) (size : (k : ℚ) ≤ H ^ 2) : Feasible many S (2 * H) := by
  obtain ⟨P, prices, bound⟩ := omit_helper many hp size
  refine ⟨by linarith only [hp], P, prices, fun p member => bound p ?_⟩
  exact fun eq => gap.2.2.2 (eq ▸ member)

theorem FirstGap.lower (gap : FirstGap S k) (ok : Feasible many S B) :
    (k : ℚ) ≤ 64 * (1+B) * (3 + 2*B) := by
  obtain ⟨nn, P, prices, bound⟩ := ok
  have left := bound .lead gap.1
  have right := bound .current gap.2.1
  refine le_trans (helper_bound many prices nn ?_ ?_) (le_of_eq (by ring))
  · rintro p (rfl | rfl)
    · exact left
    exact right
  intro i lt win
  obtain ⟨n, w, live, profit⟩ := win.2 B
  exact profit.not_ge (bound _ (gap.2.2.1 i lt) n w live)

/-- Explicit rational bounds. Taking an infimum or assuming it is
attained is unnecessary. Even at a perfect square no rounding of the
lower bound is used. -/
theorem square_root (gap : FirstGap S k) (many : Long h) :
    Feasible many S (feasibleUpper k) ∧ ∀ B, Feasible many S B →
      (k : ℚ) ≤ 192 * (1+B)^2 := by
  refine ⟨gap.upper many (by simp : (1 : ℚ) ≤ (k.sqrt : ℚ)+1) ?_, fun B ok => ?_⟩
  · rw [sq]
    exact_mod_cast (Nat.lt_succ_sqrt k).le
  exact (gap.lower ok).trans (by nlinarith only [ok.1, sq_nonneg B])

/-- The quantitative test also separates every fixed cap from the
qualitative demand for some bound on each reader. -/
theorem feasible_iff (many : Long h) (S : Set Person) :
    (∃ B, Feasible many S B) ↔ S ≠ Set.univ := by
  constructor
  · rintro ⟨B, _, P, prices, cap⟩ rfl
    obtain ⟨p, win⟩ := winner many prices
    obtain ⟨n, w, live, profit⟩ := win.2 B
    exact profit.not_ge (cap p trivial n w live)
  intro proper
  by_cases lead : Person.lead ∈ S
  · by_cases current : Person.current ∈ S
    · obtain ⟨i, gap⟩ := exists_gap lead current proper
      exact ⟨_, (square_root gap many).1⟩
    obtain ⟨P, prices, cap⟩ := Principals.bound many true
    exact ⟨8, by norm_num, P, prices, fun p hp =>
      cap p fun eq => current ((show p = .current from eq) ▸ hp)⟩
  obtain ⟨P, prices, cap⟩ := Principals.bound many false
  exact ⟨8, by norm_num, P, prices, fun p hp =>
    cap p fun eq => lead ((show p = .lead from eq) ▸ hp)⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling
