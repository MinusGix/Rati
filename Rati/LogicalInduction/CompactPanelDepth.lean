/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelTarget
import Rati.LogicalInduction.UniversalForward

/-!
# Detecting insufficient depth with continuous strategies

On menus with gaps in every portfolio projection a lack of depth
is visible to a single expression strategy. Funding daily unit orders
at the benchmark is sufficient. The benchmark itself can be unsafe.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}


/-- Start at any prescribed date and choose enough sale opportunities
to cover the required gain, even if there is never a purchase. -/
theorem delayed (live : ∀ n, (W.atDay n).Nonempty)
    (finite : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (gaps : ∀ᶠ n in Filter.atTop, Gaps (D n))
    (fund : DailyFunding W eval Q) (bad : ¬ Depth W eval Q)
    (m : ℕ) (a : ℚ) (ap : 0 < a) :
    ∃ z, Risk.Backed W eval z ∧ (∀ i < m, (z.day i).orders = []) ∧
      ∃ N : ℕ, ∀ P : Market Φ ℚ, Fits D P →
        ∃ n < N, ∃ w ∈ W.atDay n, a < worldProfit P eval (z.toTrader P) w n := by
  obtain ⟨t, B, bp, low⟩ := fund
  let M := 8 * (a+2)
  let ε := (3*M)⁻¹
  have mp : 0 < M := by unfold M; positivity
  have pos : 0 < ε := by unfold ε; positivity
  have eq : M * (3 * ε) = 1 := by
    rw [← mul_assoc, mul_comm M, mul_inv_cancel₀ (by positivity : 3*M ≠ 0)]
  have big : 2 + 2*a < 1 + M * (1 / 2 - 2 * ε) := by
    linarith only [eq, ap, show M = 8 * (a+2) from rfl]
  obtain ⟨k, high⟩ := exists_nat_gt ((2 + 2*a) / (ε / B))
  obtain ⟨S, T, g, size, after, plan⟩ := plans finite gaps bad pos (max t m) k
  have enough : 2 + 2*a < S.card * (ε / B) := by
    rw [size]
    exact (div_lt_iff₀ (div_pos pos bp)).mp high
  have funded (T : Trader Φ ℚ) (late : ∀ i < max t m, T i = 0) :=
    low T fun i hi => late i (hi.trans_le (le_max_left ..))
  obtain ⟨z, safe, idle, high⟩ := plan.trade live funded after pos bp mp eq enough big
  exact ⟨z, safe, fun i hi => idle i (hi.trans_le (le_max_right ..)), high⟩

theorem skew (live : ∀ n, (W.atDay n).Nonempty)
    (gaps : ∀ᶠ n in Filter.atTop, Gaps (D n))
    (fund : DailyFunding W eval Q) (bad : ¬ Depth W eval Q) :
    ∃ z, Risk.Backed W eval z ∧ Forces W eval D z := by
  by_cases finite : ∀ n, FiniteUpside (W.atDay n) eval Set.univ
  · exact Risk.pool_for (test := Fits D) (delayed live finite gaps fund bad)
  exact unbounded finite

theorem Individual.secure (live : ∀ n, (W.atDay n).Nonempty)
    (gaps : ∀ᶠ n in Filter.atTop, Gaps (D n))
    (fund : DailyFunding W eval Q) (ok : Individual W eval D) :
    IsLogicalInductorStream W eval Set.univ Q := by
  refine fund.safe_iff.mpr ⟨ok.finiteUpside, ?_⟩
  by_contra bad
  obtain ⟨_, low, high⟩ := skew live gaps fund bad
  exact ok.reject low high

/-- Gaps are needed for the depth test. The other two attacks
already work on arbitrary rows. -/
theorem obstruction (live : ∀ n, (W.atDay n).Nonempty)
    (gaps : ∀ᶠ n in Filter.atTop, Gaps (D n))
    (fund : DailyFunding W eval Q)
    (bad : ¬ ((∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
      Depth W eval Q ∧ Budget W eval Q D)) :
    ∃ z, Risk.Backed W eval z ∧ Forces W eval D z := by
  by_cases finite : ∀ n, FiniteUpside (W.atDay n) eval Set.univ
  case neg => exact unbounded finite
  by_cases deep : Depth W eval Q
  case neg => exact skew live gaps fund deep
  obtain ⟨z, low, high⟩ := attack fund (D := D) fun ok => bad ⟨finite, deep, ok⟩
  exact ⟨z, low, high.forces live⟩

/-- With gaps but no compactness assumption we still get an exact
criterion for a selector, assuming eventual coordinate bounds. -/
theorem joint_of_gaps (bounded : ∃ t, Bounded (W.atDay t) eval)
    (live : ∀ n, (W.atDay n).Nonempty) (gaps : ∀ᶠ n in Filter.atTop, Gaps (D n))
    (fund : DailyFunding W eval Q) :
    Joint W eval D ↔ (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
      Depth W eval Q ∧ Budget W eval Q D := by
  refine ⟨fun ok => ?_, fun ⟨finite, deep, pass⟩ =>
    (pass.select (C := ℕ) (V := Bool) bounded (fund.safe_iff.mpr ⟨finite, deep⟩)).joint⟩
  exact ⟨ok.individual.finiteUpside, (fund.safe_iff.mp
    (ok.individual.secure live gaps fund)).2, ok.individual.budget live fund⟩
end Panel

end Rati.LogicalInduction.Compact
