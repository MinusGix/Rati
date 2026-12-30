/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandCounter

/-!
# One funded expression works on all admissible price paths

The conditional strategy starts with two units. Halve its orders,
then apply the wealth guard on every path. The true branch of the
original strategy always retains one unit. Both branches remain
nonnegative. Hence the guard changes nothing on the menu, and the
same market-independent deadlines apply with twice the target.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Band

open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal)
open OpenFrontier Universal.Effective
open Adaptive (Policy)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)
variable {D : Prices} {A : Set ℚ} {P : Path} {u : Bits}
  {k i n : ℕ} {c : ℚ}
open Universal (FiniteCost)
variable {M : ℕ → Set ℚ} {a : ℕ → ℚ} {l r : ℚ}
namespace Counter

open Moving.Gate (sales step rule)
open Diagonal (discount mark orders)
open Diagonal.Game (history quantity)
open Profile.Syntax (code code_eq)
open Existence.Language hiding quantity
variable {σ : Type*} {s : ℕ → ℚ → σ} {b : ℕ → σ}

noncomputable section

open Diagonal.Game (trade capital_history)

def script (s : ℕ → ℚ → σ) (b : ℕ → σ) := Shield.guarded (raw s b)

theorem valid (s : ℕ → ℚ → σ) (b : ℕ → σ) : Legal (script s b) := Shield.legal (legal s b)

theorem funded (s : ℕ → ℚ → σ) (b : ℕ → σ) :
    Profile.Funded (code (valid s b)).toTrader := Shield.floor (legal s b)

theorem pass (s : ℕ → ℚ → σ) (P : Path) (n : ℕ) :
    Shield.clip (1/2 * mark (discount P) (quantity (rule s) P) n)
      (P n n) (1/2 * quantity (rule s) P n) = 1/2 * quantity (rule s) P n := by
  have reserve := Moving.Gate.reserve s (history P n)
  rw [capital_history] at reserve
  apply Shield.full (by linarith only [reserve])
  have low := Moving.Gate.risk s P
  rw [Moving.Gate.execute_policy, trade] at low
  have next := (Diagonal.marks_iff P _ (-2 ≤ ·)).mp low n
  simp only [mark, sum_range_succ, discount] at next ⊢
  constructor <;> linarith only [next.1, next.2]

theorem copy (agrees : matchPath s b P) :
    (code (valid s b)).toTrader P = fun n => (1/2 : ℚ) • trade (rule s) P n := by
  have cash (j) : (Shield.balance (raw s b) j).eval P =
      1/2 * mark (discount P) (quantity (rule s) P) j := by
    induction j with
    | zero => simp [Shield.balance, ExpressibleFeature.eval, mark]
    | succ j ih =>
      rw [Shield.next, Shield.eval, ih, raw_eq agrees, pass, mark, mark, sum_range_succ,
        mul_add, ← mul_assoc]
      rfl
  rw [code_eq]
  funext n
  simp only [orders, trade, script, Shield.eval, cash, raw_eq agrees, pass,
    Finsupp.smul_single, smul_eq_mul]

theorem deadline (lack : ¬ Moving.Windows s) (b : ℕ → σ) (B : ℚ) :
    ∃ N, ∀ P : Path, matchPath s b P →
      ∃ n < N, ∃ w ∈ bits.atDay n,
        B < worldProfit P bitPayoff ((code (valid s b)).toTrader P) w n := by
  obtain ⟨N, hit⟩ := Moving.Gate.witness lack (H := 2 * max 0 B + 3)
    (by linarith [le_max_left (0 : ℚ) B])
  refine ⟨N, fun P agrees => ?_⟩
  obtain ⟨n, before, w, live, gain⟩ := hit P
  refine ⟨n, before, w, live, ?_⟩
  rw [Moving.Gate.execute_policy] at gain
  rw [copy agrees, worldProfit_smul]
  linarith only [gain, le_max_right (0 : ℚ) B]

theorem diagonal (lack : ¬ Moving.Windows (test M)) :
    ∃ (r : ℕ → Feature) (ok : Legal r), Profile.Funded (code ok).toTrader ∧
      ∀ B, ∃ N, ∀ P : Path, (∀ n, P n n ∈ M n) →
        ∃ n < N, ∃ w ∈ bits.atDay n, B < worldProfit P bitPayoff ((code ok).toTrader P) w n := by
  refine ⟨_, valid (test M) (fun _ => none), funded _ _, fun B => ?_⟩
  obtain ⟨N, force⟩ := deadline lack (fun _ => none) B
  exact ⟨N, fun P fit => force P (fun i => allowed (fit i))⟩

end

end Counter

end Band

end Rati.LogicalInduction.Compact
