/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelUniversal
import Rati.LogicalInduction.UniversalSampling

/-!
# Testing a row directly against future evidence

Ask the permitted row to cover every later certified floor on a
finite set of portfolios. A portfolio and its negative can be in
the same set. No price path or proposed reference is an input.
When every portfolio at a date can be made simultaneously precise,
these tests agree up to a summable allowance with the benchmark tests.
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


/-- Each member of the panel has an absolute unit range limit.
All later lower bounds on it must be honored by the same row. -/
def FutureTest (W : WorldStream World) (eval : World → Φ → ℚ)
    (i : ℕ) (A : Set (Φ → ℚ)) (a : ℚ) :=
  ∀ F : Finset (Portfolio Φ ℚ), ∃ p ∈ A, ∀ q ∈ F,
    Spread (W.atDay i) eval q 1 → ∀ n ≥ i, ∀ b,
      (∀ w ∈ W.atDay n, b ≤ value (eval w) q) → b - value p q ≤ a

def FutureBudget (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  (∀ n, (D n).Nonempty) ∧ ∃ m e, FiniteCost e ∧
    ∀ n ≥ m, FutureTest W eval n (D n) (e n)

variable {f : ℕ → ℕ}

theorem Test.future (rule : Horizon W eval f e) (sample : Samples W eval f Q)
    (live : ∀ n, (W.atDay n).Nonempty) (ok : Test (W.atDay i) eval (Q i) A a) :
    FutureTest W eval i A (a + e i) := by
  intro F
  obtain ⟨p, fit, pass⟩ := ok F
  refine ⟨p, fit, fun q hq wide n _ b low => ?_⟩
  obtain ⟨v, hv, eq⟩ := sample i
  obtain ⟨w, hw⟩ := live (max n (f i))
  have gap := rule.small i q wide w (W.anti (le_max_right ..) hw) v hv
  have high := pass q hq wide
  rw [eq] at high
  linarith only [gap, high, low w (W.anti (le_max_left ..) hw)]

theorem FutureTest.test (rule : Horizon W eval f e) (sample : Samples W eval f Q)
    (ok : FutureTest W eval i A a) :
    Test (W.atDay i) eval (Q i) A (a + e i) := by
  intro F
  obtain ⟨p, fit, pass⟩ := ok F
  refine ⟨p, fit, fun q hq wide => ?_⟩
  obtain ⟨v, hv, eq⟩ := sample i
  rw [eq]
  have high := pass q hq wide (f i) (rule.later i) (value (eval v) q - e i)
    (fun w hw => sub_le_comm.mp (rule.small i q wide v hv w hw))
  linarith only [high]

theorem future_iff (rule : Horizon W eval f e) (cost : FiniteCost e)
    (sample : Samples W eval f Q) (live : ∀ n, (W.atDay n).Nonempty) :
    FutureBudget W eval D ↔ Budget W eval Q D := by
  constructor
  · rintro ⟨fit, m, g, paid, ok⟩
    exact ⟨fit, m, _, paid.add cost, fun n late => (ok n late).test rule sample⟩
  rintro ⟨fit, m, g, paid, ok⟩
  exact ⟨fit, m, _, paid.add cost, fun n late => (ok n late).future rule sample live⟩

theorem FutureBudget.select (bounded : ∃ t, Bounded (W.atDay t) eval)
    (live : ∀ n, (W.atDay n).Nonempty) (all : UniformlyResolves W eval)
    (finite : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (keep : Persists W eval) (pass : FutureBudget W eval D) :
    Selects C V W eval D := by
  obtain ⟨f, rule⟩ := all.horizon (e := fun i => (1 / 2 : ℚ) ^ (i+1)) (fun _ => by positivity)
  obtain ⟨Q, sample⟩ := samples_exist live eval f
  exact Budget.select bounded (rule.safe half_cost all.resolves finite keep sample)
    ((future_iff rule half_cost sample live).mp pass)

theorem funding (contracts : Contracts W eval) (rule : Horizon W eval f e)
    (cost : FiniteCost e) (sample : Samples W eval f Q) : DailyFunding W eval Q := by
  refine contracts.funding_of_variation (rule.variation cost sample) (a := 0) ?_
  intro i _ q d _ wide w hw
  obtain ⟨v, hv, eq⟩ := sample i
  rw [eq]
  linarith only [wide v (W.anti (rule.later i) hv) w hw]

/-- Failure of the menu budget gives an eventual win in every world
even if the evidence has no safe market at all. -/
theorem future_attack (live : ∀ n, (W.atDay n).Nonempty)
    (contracts : Contracts W eval) (fail : ¬ FutureBudget W eval D) :
    ∃ z, Risk.Backed W eval z ∧ Wins W eval D z := by
  obtain ⟨f, rule⟩ := contracts.horizon
  obtain ⟨Q, sample⟩ := samples_exist live eval f
  exact attack (funding contracts rule half_cost sample)
    (fun ok => fail ((future_iff rule half_cost sample live).mpr ok))

theorem Individual.future (live : ∀ n, (W.atDay n).Nonempty)
    (contracts : Contracts W eval) (ok : Individual W eval D) :
    FutureBudget W eval D := by
  by_contra bad
  obtain ⟨_, low, high⟩ := future_attack live contracts bad
  exact ok.reject low (high.forces live)
end Panel

end Rati.LogicalInduction.Compact
