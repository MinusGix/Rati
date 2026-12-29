/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalReadout

/-!
# One observed price at a time

Checking each bounded book to arbitrary precision on arbitrarily late
dates suffices for agreement on a determining dictionary. See
`UniversalFiniteRead` for the converse with finite batches.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {books : ℕ → Portfolio Φ R}

/-- A portfolio can be measured in ordinary units once it has finite
spread. It need not be bounded at the time of the first observation. -/
def BoundedPayoff (W : WorldStream World) (eval : World → Φ → R) (q : Portfolio Φ R) : Prop :=
  ∃ i, ∃ d : R, 0 ≤ d ∧ Spread (W.atDay i) eval q d

variable [Archimedean R]

/-- One observation per accuracy and start date on a fixed position
implies convergence of that position's quoted values. -/
theorem BoundedPayoff.converges (bounded : BoundedPayoff W eval q)
    (live : ∀ i, (W.atDay i).Nonempty)
    (pv : FiniteVariation W eval P) (qv : FiniteVariation W eval Q)
    (often : ∀ m, ∀ ε : R, 0 < ε → ∃ i ≥ m, |value (P i) q - value (Q i) q| ≤ ε)
    (pos : 0 < ε) : ∃ m, ∀ i ≥ m, |value (P i) q - value (Q i) q| ≤ ε := by
  obtain ⟨t, d, nn, width⟩ := bounded
  let e := ε / (2 * d + 1)
  have he : 0 < e := by unfold e; positivity
  have cancel : e * (2 * d + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨a, ta, first⟩ := pv.small t he
  obtain ⟨b, _, second⟩ := qv.small t he
  obtain ⟨n, hn, gap⟩ := often (max a b) e he
  refine ⟨n, fun i hi => ?_⟩
  have an := (le_max_left ..).trans hn
  have span := width.mono (W.anti (ta.trans an))
  have left := (first.later an).distance_nonneg hi (live i) nn span
  have right := (second.later ((le_max_right ..).trans hn)).distance_nonneg hi (live i) nn span
  rw [abs_le] at gap left right ⊢
  constructor <;> linarith

namespace Dictionary

/-- Simultaneous observations are unnecessary. Every book can be
checked on its own sequence of dates. -/
theorem Determines.individual (test : Determines W eval books)
    (live : ∀ i, (W.atDay i).Nonempty)
    (bounded : ∀ j, BoundedPayoff W eval (books j))
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q)
    (often : ∀ j m, ∀ ε : R, 0 < ε →
      ∃ i ≥ m, |value (P i) (books j) - value (Q i) (books j)| ≤ ε) :
    Approaches W eval P Q :=
  test _ _ psafe qsafe (approaches_of_claims live (safe_read psafe books)
    (safe_read qsafe books) fun j _ pos => (bounded j).converges live
      (variation_of_li psafe) (variation_of_li qsafe) (often j) pos)

end Dictionary
end Rati.LogicalInduction.Universal
