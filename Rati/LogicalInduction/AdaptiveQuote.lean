/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.QuoteDistance
import Rati.LogicalInduction.AdaptiveBatch

/-!
# Checking joint prices with one predicted direction

Choose the claims, comparison vertices, tolerance and estimate before
seeing today's quote. A single normalized portfolio witnesses the estimate's
distance to the convex hull. Its stake varies continuously with today's
prices. The bound charges twice the forecast error and allows approximate
coverage of plausible worlds.
-/

namespace Rati.LogicalInduction.AdaptiveQuote

open MovingClaims QuoteDistance

variable {Φ World : Type*}

/-- Both dimensions may vary from one day to the next. The vertices can
represent graded payoffs. They need not themselves be plausible worlds. -/
structure Panel (Φ : Type*) where
  width : ℕ
  count : ℕ
  claims : Fin (width + 1) → Φ
  pay : Fin (count + 1) → Fin (width + 1) → ℚ
  tolerance : ℚ
  nonneg : 0 ≤ tolerance

namespace Panel

variable (q : Panel Φ)

def read (v : Φ → ℚ) := fun j => v (q.claims j)

noncomputable def distance (v : Φ → ℚ) := (optimal q.pay (q.read v)).δ

def test (h : Fin (q.width + 1) → ℚ) (upper : ℚ) : Test Φ :=
  ⟨(List.finRange (q.width + 1)).map fun j => (q.claims j, h j),
    upper + q.tolerance, 1, zero_le_one⟩

theorem quote (h : Fin (q.width + 1) → ℚ) (upper : ℚ) (v : Φ → ℚ) :
    (q.test h upper).quote v = ∑ j, h j * q.read v j := by
  simp only [test, Test.quote, List.map_map, Function.comp_def, read]
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  simp

/-- A listed payoff has zero distance. Approximate or convex coverage
also suffices for the trading guarantee. -/
theorem listed {v : Φ → ℚ} (i) (row : ∀ j, q.read v j = q.pay i j) :
    q.distance v ≤ q.tolerance := by
  refine ((optimal _ _).fits_iff _).mpr
    ⟨fun k => if i = k then 1 else 0, fun k => by dsimp only; split <;> simp,
      by simp, ?_⟩
  intro j
  simpa [ite_mul, row] using q.nonneg

end Panel

/-- An optimal dual witness may be supplied by a separate optimizer.
The emitted test only needs the portfolio and its certified upper bound. -/
structure Forecast (Φ : Type*) where
  panel : Panel Φ
  estimate : Fin (panel.width + 1) → ℚ
  proof : Witness panel.pay estimate

namespace Forecast

variable (f : Forecast Φ)

def test := f.panel.test f.proof.h f.proof.upper

theorem valid (v : Φ → ℚ) (fits : f.panel.distance v ≤ f.panel.tolerance) :
    f.test.quote v ≤ f.test.upper := by
  have h := (optimal f.panel.pay (f.panel.read v)).guarantees_iff
    ((∑ j, f.proof.h j * f.panel.read v j) - f.proof.upper)
  have le := h.mpr ⟨f.proof.h, f.proof.norm, fun i => by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_le_sub_left (f.proof.valid i) _⟩
  rw [test, Panel.quote]
  exact sub_le_iff_le_add'.mp (le.trans fits)

theorem detects (v : Φ → ℚ) {ε : ℚ}
    (err : ∀ j, |f.estimate j - f.panel.read v j| ≤ ε) :
    max 0 (f.panel.distance v - f.panel.tolerance - 2 * ε) ≤ f.test.excess v := by
  have h := f.proof.published_bound (optimal _ (f.panel.read v)) err
  unfold Test.excess test
  rw [Panel.quote]
  simp only [Panel.test, Panel.distance]
  apply max_le (le_max_left _ _)
  rcases le_total ((∑ j, f.proof.h j * f.panel.read v j) - f.proof.upper) 0 with lo | hi
  · rw [max_eq_left lo] at h
    exact le_trans (by linarith only [h, f.panel.nonneg]) (le_max_left _ _)
  · rw [max_eq_right hi] at h
    exact le_trans (by linarith only [h]) (le_max_right _ _)

end Forecast

abbrev Predict (Φ : Type*) := (n : ℕ) → (Fin n → Φ → ℚ) → Forecast Φ

def one (pick : Predict Φ) : AdaptiveBatch.Schedule Φ := fun n h => [(pick n h).test]

def current (pick : Predict Φ) (P : Market Φ ℚ) (n : ℕ) := pick n (fun i => P i.val)

/-- The bound concerns true distance at the published prices. No
guarantee of small forecast errors is built into the hypothesis. -/
theorem bounded_predicted {W : WorldStream World} {eval : World → Φ → ℚ}
    {P : Market Φ ℚ} (pick : Predict Φ) (ε : ℕ → ℚ)
    (live : ∀ n, (W.atDay n).Nonempty)
    (valid : ∀ n, ∀ w ∈ W.atDay n, let q := (current pick P n).panel
      q.distance (eval w) ≤ q.tolerance)
    (err : ∀ n, let f := current pick P n
      ∀ j, |f.estimate j - f.panel.read (P n) j| ≤ ε n)
    (safe : ¬ExploitsStream W eval P ((AdaptiveBatch.policy (one pick)).toTrader P)) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1),
      (let q := (current pick P n).panel
       (max 0 (q.distance (P n) - q.tolerance - 2 * ε n))^2) ≤ C := by
  obtain ⟨C, h⟩ := AdaptiveBatch.bounded (one pick) live (eval := eval) (P := P)
    (fun n w hw t mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact (current pick P n).valid _ (valid n w hw)) safe
  refine ⟨C, fun N => le_trans (Finset.sum_le_sum fun n _ => ?_) (h N)⟩
  have le := (current pick P n).detects _ (err n)
  change _ ≤ AdaptiveBatch.charge [(current pick P n).test] (P n)
  rw [AdaptiveBatch.charge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Test.loss, show (current pick P n).test.weight = 1 from rfl, one_mul]
  exact pow_le_pow_left₀ (le_max_left _ _) le 2

end Rati.LogicalInduction.AdaptiveQuote
