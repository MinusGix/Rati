/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniform

/-!
# Arbitrarily fine menus in the clearing step

For a dense menu the market maker can move a candidate quote
slightly. The whole active firm's Lipschitz and size bounds control
the change in every live world's profit. First ask for half the
allowed error and spend the other half on selecting permitted prices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}
variable {D : ℕ → Φ → Set ℚ} {A : Set ℚ} {x y ε : ℚ}

def Dense (A : Set ℚ) :=
  ∀ l r, 0 < l → l < r → r < 1 → ∃ q ∈ A, l < q ∧ q < r

theorem Dense.approx (dense : Dense A) (unit : 0 ≤ x ∧ x ≤ 1) (pos : 0 < ε) :
    ∃ y ∈ A, (0 ≤ y ∧ y ≤ 1) ∧ |y - x| ≤ ε := by
  have gap : max 0 (x - ε) < min 1 (x + ε) := by
    rw [max_lt_iff]
    exact ⟨lt_min zero_lt_one (by linarith [unit.1]), lt_min (by linarith [unit.2])
      (by linarith)⟩
  obtain ⟨l, hl, more⟩ := exists_between gap
  obtain ⟨r, lt, hr⟩ := exists_between more
  obtain ⟨lo, below⟩ := max_lt_iff.mp hl
  obtain ⟨hi, above⟩ := lt_min_iff.mp hr
  obtain ⟨y, ok, left, right⟩ := dense l r lo lt hi
  exact ⟨y, ok, ⟨(lo.trans left).le, (right.trans hi).le⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem error {a b p q v B L δ : ℚ} (unit : 0 ≤ p ∧ p ≤ 1)
    (pay : 0 ≤ v ∧ v ≤ 1) (close : |p - q| ≤ δ)
    (size : |b| ≤ B) (change : |a - b| ≤ L * δ) :
    a * (v-p) - b * (v-q) ≤ (L + B) * δ := by
  have one : |v - p| ≤ 1 := abs_le.mpr ⟨by linarith [unit.2, pay.1], by linarith [unit.1, pay.2]⟩
  have first : (a-b) * (v-p) ≤ L * δ :=
    (le_abs_self _).trans ((abs_mul ..).trans_le
      ((mul_le_of_le_one_right (abs_nonneg _) one).trans change))
  have second : b * (q-p) ≤ B * δ := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul size close (abs_nonneg _) ((abs_nonneg _).trans size)
  linarith only [first, second]

private theorem expand {q : Portfolio Φ ℚ} {s : Finset Φ} (incl : q.support ⊆ s)
    (V : Φ → ℚ) (eval : World → Φ → ℚ) (w : World) (n : ℕ) :
    portfolioProfit (fun _ => V) eval q w n = ∑ i ∈ s, q i * (eval w i - V i) := by
  unfold portfolioProfit Finsupp.sum
  exact sum_subset incl fun i _ miss => by simp [Finsupp.notMem_support_iff.mp miss]

/-- The slack is strict and independent of the world. -/
theorem step [DecidableEq Φ] (dense : ∀ n j, Dense (D n j))
    (fp : FiniteProjectionStream W eval)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (book : ℕ → ExprStrategy Φ ℚ) (hist : History Φ) (n : ℕ) :
    ∃ q : Proposer.Quote Φ, (∀ j, q.val j ∈ D n j) ∧
      Proposer.passes fp book hist.val n q.val = true := by
  let s := tradingFirmClaims book n
  let F := tradingFirmDay fp book hist.val n
  obtain ⟨B, size⟩ := tradingFirmDay_bounded fp book hist.val hist.property n
  obtain ⟨L, nn, lip⟩ := tradingFirmDay_lipschitz fp unit book hist.val hist.property n
  have supp (V) : (F V).support ⊆ s := tradingFirmDay_support_subset ..
  let ε := (1 / 2 : ℚ) ^ (n+1) / 2
  have pos : 0 < ε := by unfold ε; positivity
  obtain ⟨V, legal, cap⟩ := exists_marketMaker_day eval s F B L nn (fun V _ => supp V)
    size lip ε pos n
  let R := (s.card : ℚ) * (L + |B|) + 1
  let δ := ε / R
  have room : 0 < R := by unfold R; positivity
  have small : 0 < δ := div_pos pos room
  choose Q ok prices near using fun i => (dense n i).approx (legal i) small
  refine ⟨⟨Q, prices⟩, ok, (Proposer.passes_iff ..).mpr fun w hw => ?_⟩
  have pay := unit w (W.anti (Nat.zero_le n) hw)
  have change := lip Q V prices legal δ small.le fun i _ => near i
  have diff : portfolioProfit (fun _ => Q) eval (F Q) w n -
      portfolioProfit (fun _ => V) eval (F V) w n ≤ ε := by
    rw [expand (supp Q), expand (supp V), ← sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ s, (L + |B|) * δ :=
        sum_le_sum fun i mem => error (prices i) (pay i) (near i)
          ((size V legal i mem).trans (le_abs_self B)) (change i mem)
      _ ≤ R * δ := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) small.le
      _ = ε := mul_div_cancel₀ _ room.ne'
  have bound := cap w pay
  change portfolioProfit (fun _ => Q) eval (F Q) w n ≤ _
  unfold ε at bound diff
  linarith only [diff, bound]

theorem dense_market (dense : ∀ n j, Dense (D n j))
    (fp : FiniteProjectionStream W eval)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (h : Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, 0 ≤ P u n j ∧ P u n j ≤ 1) ∧ (∀ u n j, P u n j ∈ D n j) ∧
      ∀ u, IsLogicalInductorStream W eval
        (Set.range fun k => (e u k).toTrader (P u)) (P u) := by
  classical
  exact restricted (fun n q => ∀ j, q j ∈ D n j) fp unit (step dense fp unit) h

end Uniform

end Rati.LogicalInduction.Compact
