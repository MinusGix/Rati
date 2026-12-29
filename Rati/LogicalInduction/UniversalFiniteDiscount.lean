/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFiniteDiscountMenu
import Rati.LogicalInduction.UniversalFundingExact

/-!
# Attainment of the best carry rate over an arbitrary ordered field

With finitely many current payoff profiles the tightest financing ratio
is a finite minimum. A single portfolio, normalized to unit value above
its floor at the next quote, attains that minimum even when it is zero.
The exact wealth criterion therefore applies to rational prices without
completeness, including when the set of traded claims is infinite.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
  {s : Set World} {p : Φ → R} {G : R}

open Discount in
/-- The minimum old cost of a nonnegative affine payoff worth one at
the new quote. Only the old quote has to respect certified floors. -/
theorem bestCarry_attained (finite : (eval '' s).Finite) (live : s.Nonempty)
    (respect : Respects s eval p) (p' : Φ → R) :
    ∃ (r : R) (q : Portfolio Φ R) (b : R), BestCarry s eval p p' r ∧
      (∀ w ∈ s, b ≤ value (eval w) q) ∧ value p' q - b = 1 ∧ value p q - b = r := by
  obtain ⟨H, ne, ok, test⟩ := menu finite p'
  obtain ⟨h, hh, least⟩ := H.exists_min_image (fun x => net p x / net p' x) ne
  let r := net p h / net p' h
  have low (w) (hw : w ∈ s) : h.2 ≤ value (eval w) h.1 :=
    sub_nonneg.mp ((ok h hh).1 w hw)
  have pos := (ok h hh).2
  have nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr (respect _ _ low live)) pos.le
  have best : BestCarry s eval p p' r := by
    refine ⟨test p respect live r nn ?_, fun z hz => (le_div_iff₀ pos).mpr (hz.2 _ _ low)⟩
    exact fun y hy => (le_div_iff₀ (ok y hy).2).mp (least y hy)
  let c := (net p' h)⁻¹
  refine ⟨r, c • h.1, c * h.2, best, ?_, ?_, ?_⟩
  · intro w hw
    rw [value_smul]
    exact mul_le_mul_of_nonneg_left (low w hw) (inv_nonneg.mpr pos.le)
  · rw [value_smul, ← mul_sub]
    exact inv_mul_cancel₀ pos.ne'
  · rw [value_smul, ← mul_sub]
    exact inv_mul_eq_div _ _

theorem bestCarry_of_finite_profiles (finite : (eval '' s).Finite) (live : s.Nonempty)
    (respect : Respects s eval p) (p' : Φ → R) : ∃ r, BestCarry s eval p p' r := by
  obtain ⟨r, _, _, best, _⟩ := bestCarry_attained finite live respect p'
  exact ⟨r, best⟩

theorem bestCarry_of_finite (finite : s.Finite) (live : s.Nonempty)
    (respect : Respects s eval p) (p' : Φ → R) : ∃ r, BestCarry s eval p p' r :=
  bestCarry_of_finite_profiles (finite.image eval) live respect p'

theorem Admissible.rates_of_finite_profiles (ok : Admissible W eval P)
    (live : ∀ i, (W.atDay i).Nonempty) (finite : ∀ i, (eval '' W.atDay i).Finite) :
    ∃ r, Rates W eval P r := by
  choose r h using fun i => bestCarry_of_finite_profiles (finite i) (live i) (ok i) (P (i + 1))
  exact ⟨r, h⟩

theorem Admissible.rates_of_finite (ok : Admissible W eval P)
    (live : ∀ i, (W.atDay i).Nonempty) (finite : ∀ i, (W.atDay i).Finite) :
    ∃ r, Rates W eval P r :=
  ok.rates_of_finite_profiles live (fun i => (finite i).image eval)

/-- Exact adjacent-quote criterion under finiteness of the daily
payoff profiles. The wealth bound itself forces admissibility. -/
theorem wealth_iff_funded_of_finite_profiles (finite : ∀ i, (eval '' W.atDay i).Finite)
    (live : ∀ i, (W.atDay i).Nonempty) (one : 1 ≤ G) :
    WealthAt W eval P 0 (G - 1) ↔
      ∃ u, u 0 = 1 ∧ Funded W eval P u (1 / G) := by
  have pos := zero_lt_one.trans_le one
  constructor
  · intro cap
    have ok : Admissible W eval P := by
      intro i
      exact (one_day_of_wealth cap (Nat.zero_le i)).respects (sub_nonneg.mpr one)
        (Within.refl _ _ _ (one_div_nonneg.mpr (by linarith)))
    obtain ⟨r, best⟩ := ok.rates_of_finite_profiles live finite
    exact ⟨_, balance_zero r, best.funded ok one cap⟩
  rintro ⟨u, first, cert⟩
  simpa only [first, one_div, inv_inv] using cert.wealth
    (one_div_pos.mpr pos) (by rw [first]; exact (div_le_one pos).mpr one)

end Rati.LogicalInduction.Universal
