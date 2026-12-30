/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalComparison
import Rati.LogicalInduction.UniversalFixedTests

/-!
# When do safe markets approach one another?

The premise concerns one fixed direction at a time. The conclusion
controls every bounded portfolio simultaneously in units of that day's
spread, and lets the test direction change with the date.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- Every currently bounded portfolio eventually has arbitrarily small
range. Dates and rates of resolution may depend on the whole portfolio. -/
def Resolves (W : WorldStream World) (eval : World → Φ → R) : Prop :=
  ∀ m q, Spread (W.atDay m) eval q 1 →
    ∀ ε : R, 0 < ε → ∃ n ≥ m, Spread (W.atDay n) eval q ε

/-- One eventual comparison per direction and precision. -/
def Agree (W : WorldStream World) (eval : World → Φ → R) (P Q : Market Φ R) : Prop :=
  ∀ m q, Spread (W.atDay m) eval q 1 → ∀ ε : R, 0 < ε →
    ∃ n ≥ m, |value (P n) q - value (Q n) q| ≤ ε

/-- Any finite range bound suffices for a test of ordinary agreement. -/
theorem Agree.test (agree : Agree W eval P Q) (width : Spread (W.atDay i) eval q d)
    (nn : 0 ≤ d) (pos : 0 < ε) :
    ∃ n ≥ i, |value (P n) q - value (Q n) q| ≤ ε := by
  have hd : 0 < d + 1 := by positivity
  have wide : Spread (W.atDay i) eval q (d + 1) := fun _ hw _ hv =>
    (width _ hw _ hv).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨n, hn, sub⟩ := agree i _ (wide.normalize hd) _ (div_pos pos hd)
  refine ⟨n, hn, ?_⟩
  rwa [value_smul, value_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd),
    inv_mul_eq_div, div_le_div_iff_of_pos_right hd] at sub

/-- The current quote gap costs no more than the two remaining budgets.
The portfolios being compared can include exact linear dependencies. -/
theorem Agree.within (agree : Agree W eval P Q) (live : ∀ n, (W.atDay n).Nonempty)
    (p : VariationAt W eval P i V) (qv : VariationAt W eval Q i B) :
    Within (W.atDay i) eval (P i) (Q i) (V+B) := by
  intro q d nn width
  by_contra! bad
  obtain ⟨n, hn, close⟩ := agree.test width nn (half_pos (sub_pos.mpr bad))
  have a := p.distance_nonneg hn (live n) nn width
  have b := qv.distance_nonneg hn (live n) nn width
  have tri := abs_sub_le (value (P i) q) (value (P n) q) (value (Q i) q)
  rw [abs_sub_comm (value (P i) q) (value (P n) q)] at tri
  linarith [abs_sub_le (value (P n) q) (value (Q n) q) (value (Q i) q)]

variable [Archimedean R]

theorem Agree.approaches (agree : Agree W eval P Q) (live : ∀ n, (W.atDay n).Nonempty)
    (pv : FiniteVariation W eval P) (qv : FiniteVariation W eval Q) :
    Approaches W eval P Q := by
  intro ε pos
  obtain ⟨a, _, p⟩ := pv.small 0 (half_pos pos)
  obtain ⟨b, _, r⟩ := qv.small 0 (half_pos pos)
  refine ⟨max a b, fun i hi => ?_⟩
  simpa only [add_halves] using agree.within live
    (p.later ((le_max_left ..).trans hi)) (r.later ((le_max_right ..).trans hi))

/-- Agreement on fixed portfolios implies uniform relative agreement. -/
theorem approaches_iff (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) :
    Approaches W eval P Q ↔ Agree W eval P Q := by
  constructor
  · intro h m q width ε pos
    obtain ⟨i, near⟩ := h ε pos
    refine ⟨max m i, le_max_left .., ?_⟩
    simpa using near _ (le_max_right m i) q 1 zero_le_one (width.mono (W.anti (le_max_left ..)))
  exact fun h => h.approaches live (variation_of_li psafe) (variation_of_li qsafe)

theorem Resolves.approaches (resolve : Resolves W eval) (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) :
    Approaches W eval P Q := by
  apply (approaches_iff live psafe qsafe).mpr
  obtain ⟨a, _, _, pdeep⟩ := depth_of_li psafe
  obtain ⟨b, _, _, qdeep⟩ := depth_of_li qsafe
  intro m q width ε pos
  obtain ⟨n, hn, small⟩ := resolve m q width ε pos
  let i := max n (max a b)
  have late : n ≤ i := le_max_left ..
  have near := (pdeep i (by unfold i; omega)).within_one (qdeep i (by unfold i; omega)) (live i)
  exact ⟨i, hn.trans late, by simpa using near _ _ pos.le (small.mono (W.anti late))⟩

end Rati.LogicalInduction.Universal
