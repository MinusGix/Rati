/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCutAgreement
import Rati.LogicalInduction.UniversalRank

/-!
# Comparing safe forecasts through partial observations

A test may declare two price vectors indistinguishable on a given day.
If its constraints on each date recur arbitrarily late, it is enough
to study pairs of static approximations of two attainable systems of
comparisons. Choosing their accuracies geometrically controls both new
price paths. This is a fixed-history result. The witnesses may depend on
future evidence and need not be available online.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {tests : ℕ → (Φ → R) → (Φ → R) → Prop}

/-- Every pair of safe markets passing all sufficiently late tests
agrees in relative units on all bounded portfolios. -/
def Identifies (W : WorldStream World) (eval : World → Φ → R)
    (tests : ℕ → (Φ → R) → (Φ → R) → Prop) : Prop :=
  ∀ P Q, IsLogicalInductorStream W eval Set.univ P →
    IsLogicalInductorStream W eval Set.univ Q →
    (∃ m, ∀ i ≥ m, tests i (P i) (Q i)) → Approaches W eval P Q

/-- Each date admits arbitrarily accurate approximations of both
systems that pass the test together. No consistency between dates
is required of the approximations. -/
def JointFits (W : WorldStream World) (eval : World → Φ → R)
    (C E : QuoteCone Φ R) (tests : ℕ → (Φ → R) → (Φ → R) → Prop) : Prop :=
  ∀ i, ∀ ε : R, 0 < ε → ∃ p p', Tracks C (W.atDay i) eval ε p ∧
    Tracks E (W.atDay i) eval ε p' ∧ tests i p p'

omit [IsStrictOrderedRing R] in
theorem Follows.jointFits (h : Follows W eval P C) (k : Follows W eval Q E)
    (live : ∀ i, (W.atDay i).Nonempty)
    (often : ∀ i m, ∃ n ≥ m, tests i (P n) (Q n)) : JointFits W eval C E tests := by
  intro i ε pos
  obtain ⟨a, first⟩ := h ε pos
  obtain ⟨b, second⟩ := k ε pos
  obtain ⟨n, hn, pass⟩ := often i (i + a + b)
  exact ⟨P n, Q n, (first n (by omega) (live _)).earlier (by omega),
    (second n (by omega) (live _)).earlier (by omega), pass⟩

variable [Archimedean R]

/-- A pair of approximations at each precision gives two actual safe
markets passing every day's test. -/
theorem JointFits.markets (h : JointFits W eval C E tests)
    (a : Attainable W eval C) (b : Attainable W eval E)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    ∃ P Q, IsLogicalInductorStream W eval Set.univ P ∧
      IsLogicalInductorStream W eval Set.univ Q ∧ Follows W eval P C ∧
      Follows W eval Q E ∧ ∀ i, tests i (P i) (Q i) := by
  choose P Q first second pass using fun i =>
    h i _ (by positivity : 0 < 1 * (1 / 2 : R) ^ (i + 1))
  obtain ⟨psafe, pclose⟩ := a.realize (m := 0) (P := P) cap (fun i _ _ => first i)
  obtain ⟨qsafe, qclose⟩ := b.realize (m := 0) (P := Q) cap (fun i _ _ => second i)
  exact ⟨P, Q, psafe, qsafe, pclose, qclose, pass⟩

theorem Identifies.compatible (test : Identifies W eval tests)
    (live : ∀ i, (W.atDay i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (a : Attainable W eval C) (b : Attainable W eval E) (joint : JointFits W eval C E tests) :
    Compatible W eval C E := by
  obtain ⟨P, Q, psafe, qsafe, h, k, pass⟩ := joint.markets a b cap
  exact h.compatible k live (test P Q psafe qsafe ⟨0, fun i _ => pass i⟩)

/-- The original pair need only pass *each fixed test* arbitrarily
late. The successful dates may differ between tests. -/
theorem Identifies.repeated (test : Identifies W eval tests)
    (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q)
    (often : ∀ i m, ∃ n ≥ m, tests i (P n) (Q n)) :
    Approaches W eval P Q := by
  obtain ⟨C, a, h⟩ := attainable_of_safe psafe
  obtain ⟨E, b, k⟩ := attainable_of_safe qsafe
  exact (h.approaches_iff k a.2.1 b.2.1 live).mpr
    (test.compatible live (unrestricted_iff.mp psafe).1 a b (h.jointFits k live often))

/-- If later tests can repeat any earlier constraint, joint
approximability is also necessary for ambiguity. -/
theorem identifies_iff_jointFits (live : ∀ i, (W.atDay i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (repeatable : ∀ i m, ∃ n ≥ m, ∀ p p', tests n p p' → tests i p p') :
    Identifies W eval tests ↔ ∀ C E, Attainable W eval C → Attainable W eval E →
      JointFits W eval C E tests → Compatible W eval C E := by
  refine ⟨fun test _ _ => test.compatible live cap, ?_⟩
  rintro all P Q psafe qsafe ⟨m, pass⟩
  obtain ⟨C, a, h⟩ := attainable_of_safe psafe
  obtain ⟨E, b, k⟩ := attainable_of_safe qsafe
  apply (h.approaches_iff k a.2.1 b.2.1 live).mpr
  apply all _ _ a b
  apply h.jointFits k live
  intro i j
  obtain ⟨n, hn, again⟩ := repeatable i (max j m)
  exact ⟨n, (le_max_left ..).trans hn, again _ _ (pass _ ((le_max_right ..).trans hn))⟩

end Rati.LogicalInduction.Universal
