/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalExistence
import Rati.LogicalInduction.UniversalFixed

/-!
# Approximating all eventual payoff floors at once

The evidence on each day may have no surviving world in common with all
future days. Nevertheless the union of all the payoff floors is coherent.
There is a path of arbitrarily small variation that stays above all such
floors up to uniformly small relative error. We need either a countable
language or order completeness. No depth or safety is claimed here.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- Include every lower bound ever verified. -/
def future (W : WorldStream World) (eval : World → Φ → R) : QuoteCone Φ R :=
  {z | ∃ n, ∀ w ∈ W.atDay n, z.2 ≤ value (eval w) z.1}

theorem future_coherent (live : ∀ n, (W.atDay n).Nonempty) :
    Coherent (future W eval) := by
  constructor
  · intro b
    constructor
    · rintro ⟨n, lo⟩
      obtain ⟨w, hw⟩ := live n
      simpa using lo w hw
    exact fun hb => ⟨0, fun _ _ => by simpa using hb⟩
  · rintro q r a b ⟨j, hj⟩ ⟨k, hk⟩
    refine ⟨max j k, fun w hw => ?_⟩
    change a+b ≤ value (eval w) (q+r)
    rw [value_add]
    exact add_le_add (hj w (W.anti (le_max_left ..) hw)) (hk w (W.anti (le_max_right ..) hw))
  · rintro q a ⟨j, h⟩ c hc
    refine ⟨j, fun w hw => ?_⟩
    change c*a ≤ value (eval w) (c • q)
    rw [value_smul]
    exact mul_le_mul_of_nonneg_left (h w hw) hc

/-- A decided cut can be approximated on any nonempty set of profiles
whose floors are valid. Only two-sided directions need be priced. -/
theorem Coherent.approximate {C : QuoteCone Φ R} [Archimedean R]
    (ok : Coherent C) (dec : Decides C) (access : Countable Φ ∨ HasSuprema R)
    (good : Valid C s eval) (live : s.Nonempty) (pos : 0 < ε) :
    ∃ p, Tracks C s eval ε p := by
  rcases access with count | lub
  · exact ok.tracks good live pos
  obtain ⟨p, quote⟩ := ok.price
  obtain ⟨w, hw⟩ := live
  refine ⟨p, fun q b demand d hd width => ?_⟩
  have hi : (-q, -(d + value (eval w) q)) ∈ C := by
    refine good _ _ (fun v hv => ?_)
    rw [value_neg, neg_le_neg_iff]
    exact sub_le_iff_le_add.mp (width v hv w hw)
  obtain ⟨a, mark⟩ := ok.has_mark dec lub demand hi
  rw [quote q a mark]
  exact (mark.le ok demand).trans (le_add_of_nonneg_right (mul_nonneg pos.le hd))

/-- The quote on day `i` must be approximately above a certified
floor even when the certificate only arrives on a later date `j`. -/
theorem future_quotes [Archimedean R] (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ n, (W.atDay n).Nonempty) (eval : World → Φ → R) (pos : 0 < ε) :
    ∃ P, VariationAt W eval P 0 (2*ε) ∧ ∀ (i j : ℕ) (q : Portfolio Φ R) (b d : R),
      (∀ w ∈ W.atDay j, b ≤ value (eval w) q) →
      0 ≤ d → Spread (W.atDay i) eval q d → b ≤ value (P i) q + ε*d := by
  obtain ⟨C, sub, ok, dec⟩ := (future_coherent (eval := eval) live).decide
  have valid (i : ℕ) : Valid C (W.atDay i) eval :=
    fun _ _ lo => sub ⟨i, lo⟩
  choose P track using fun i => ok.approximate dec access (valid i) (live i)
    (by positivity : 0 < ε * (1/2:R)^(i+1))
  refine ⟨P, dec.variation pos.le (fun i _ _ => track i), fun i j q b d lo hd width => ?_⟩
  have le : ε * (1/2:R)^(i+1) ≤ ε :=
    mul_le_of_le_one_right pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  exact (track i _ _ (valid j _ b lo) d hd width).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right le hd) _)

end Rati.LogicalInduction.Universal
