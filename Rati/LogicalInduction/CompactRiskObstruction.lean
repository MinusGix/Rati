/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskAttack
import Rati.LogicalInduction.CompactRiskPool

/-!
# Obstruction by one funded static expression sequence

A late portfolio with sufficiently large total gap value yields
one finite test with a deadline. Start increasingly ambitious
tests later and later, giving each a geometrically smaller budget.
One fixed sequence of finite orders then works on every market.
It is funded even on price paths outside all the menus.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

theorem gaps (h : Limits W eval) (bad : ¬ Affordable W eval D) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ Forces W eval D q := by
  apply pool_of_delayed
  intro m B pos
  let c := 1 / (2 * B + 2)
  have cp : 0 < c := by unfold c; positivity
  have le : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have fail : ¬ RelativeCap W eval D c m (2 * B + 2) :=
    fun cap => bad ⟨c, cp, le, m, _, cap⟩
  unfold RelativeCap at fail
  push Not at fail
  obtain ⟨S, x, d, good, large⟩ := fail
  exact attack h cp pos (mul_div_cancel₀ _ (by positivity : 2 * B + 2 ≠ 0)).le good large.le

theorem obstruction (h : Limits W eval) (bad : ¬ Admissible W eval D) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ Forces W eval D q := by
  by_cases all : ∀ n j, (D n j).Nonempty
  · by_cases prices : Precise W eval D
    · exact gaps h (fun cheap => bad ⟨all, prices, cheap⟩)
    exact stale_of_live h.live prices
  let idle : ExprStrategy Φ ℚ := ⟨fun _ => ⟨[]⟩, fun _ => Nat.zero_le _⟩
  refine ⟨idle, ?_, fun _ => ⟨0, fun P fits => (all (fun n j => ⟨P n j, fits n j⟩)).elim⟩⟩
  intro P n w _
  simp [worldProfit, dayProfit, idle, ExprStrategy.toTrader, DayStrategy.toPortfolio]

theorem Forces.wins {q : ExprStrategy Φ ℚ} (hit : Forces W eval D q) (ok : Backed W eval q)
    {P : Market Φ ℚ} (fits : Fits D P) : ExploitsStream W eval P (q.toTrader P) := by
  refine ⟨⟨1, ok P⟩, fun B => ?_⟩
  obtain ⟨_, force⟩ := hit B
  obtain ⟨n, _, high⟩ := force P fits
  exact ⟨n, high⟩

end Risk

end Rati.LogicalInduction.Compact
