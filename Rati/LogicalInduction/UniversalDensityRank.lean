/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDensityDual
import Rati.LogicalInduction.UniversalDensityLift

/-!
# Identification and extension from a countable span

The approximating dictionaries used to round price cuts can differ
from the fixed family being observed. Only the former need a countable
index set, and they may change between visits.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {ι : Type*} {books : ι → Portfolio Φ R} {Z : Market ι R}
  {κ : Type*}

open Dictionary

omit [IsStrictOrderedRing R] in
theorem Spans.contrasts (span : Spans (W.atDay i) eval books) :
    Spans ((Dictionary.contrasts W).atDay i) (Pairs.diff eval) books := by
  intro q d nn width
  have old : Spread (W.atDay i) eval q d := by
    intro w hw v hv
    have le := width (w, v) ⟨hw, hv⟩ (v, v) ⟨hv, hv⟩
    simpa only [Pairs.diff, value_sub_left, sub_self, value_zero_left, sub_zero] using le
  obtain ⟨u, a, rep⟩ := span q d nn old
  refine ⟨u, 0, fun y hy => ?_⟩
  rw [zero_add, ← value_combination, Pairs.diff, value_sub_left, value_sub_left,
    rep y.1 hy.1, rep y.2 hy.2, add_sub_add_left_eq_sub, value_combination, value_combination]

omit [IsStrictOrderedRing R] in
theorem SpannedOften.contrasts (span : SpannedOften W eval κ) :
    SpannedOften (Dictionary.contrasts W) (Pairs.diff eval) κ := by
  intro k
  obtain ⟨n, late, f, rep⟩ := span k
  exact ⟨n, late, f, rep.contrasts⟩

variable [Archimedean R] [Countable κ]

theorem SpannedOften.determines_iff (span : SpannedOften W eval κ)
    (live : ∀ n, (W.atDay n).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Determines W eval books ↔ Dense W eval books := by
  refine ⟨fun tests => ?_, fun h => h.determines live⟩
  by_contra missing
  have exactness (C : QuoteCone Φ R) (ok : Coherent C)
      (sub : moduloBooks W eval books ⊆ C) :
      Approximable (Dictionary.contrasts W) (Pairs.diff eval) 0 C :=
    span.contrasts.approximable (contrasts_live live) ok (fun i _ => contrasts_valid sub i)
  obtain ⟨Q, ok, near, far⟩ := challenge safe live (fun C good _ sub i =>
    exactness C good sub i (Nat.zero_le i) (contrasts_live live i)) missing
  exact far (tests P Q safe ok near)

theorem SpannedOften.lift (span : SpannedOften W eval κ)
    (dense : Dense W eval books) (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (keep : Persists W eval)
    (safe : IsLogicalInductorStream W (payoff eval books) Set.univ Z) :
    ∃ P, IsLogicalInductorStream W eval Set.univ P ∧
      Approaches W (payoff eval books) (read P books) Z :=
  dense.lift_of_approx (fun _ ok _ _ valid => span.approximable live ok valid)
    live cap keep safe

end Rati.LogicalInduction.Universal
