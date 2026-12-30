/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalReadoutComplete
import Rati.LogicalInduction.UniversalDensityExactGap

/-!
# Exact and approximate identification detect order completeness

Testing all countable dictionaries on one static cube suffices. Over
an incomplete field one dictionary identifies precisely for observation
schedules that include arbitrarily late exact readings.
-/

namespace Rati.LogicalInduction.Universal.Dictionary

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

namespace ExactGap

/-- Even a single noisy observation between each pair of exact readings
is harmless. Arbitrarily small positive error bars alone never suffice. -/
theorem samples_iff (gap : ¬ HasSuprema R) (days : Set ℕ) (g : ℕ → R)
    (nn : ∀ i ∈ days, 0 ≤ g i) :
    Identifies (stream R) eval (samples (stream R) eval (books gap) days g) ↔
      ∀ m, ∃ i ≥ m, i ∈ days ∧ g i = 0 := by
  refine ⟨fun test => ?_, fun often => (samples_iff_exact live nn often).mpr (exact gap)⟩
  by_contra! sparse
  obtain ⟨m, hm⟩ := sparse
  have pos : ∃ m, ∀ i ≥ m, i ∈ days → 0 < g i :=
    ⟨m, fun i hi mem => (nn i mem).lt_of_ne (hm i hi mem).symm⟩
  exact not_dense gap ((determines_iff (.inl inferInstance) live zero_safe).mp
    (determines_of_samples live pos test))

end ExactGap

/-- A test on one countable claim language, independent of the field
being complete, countable or neither. -/
theorem exact_detection_iff_complete :
    (∀ books : ℕ → Portfolio ℕ R, Exact (ExactGap.stream R) ExactGap.eval books →
      Determines (ExactGap.stream R) ExactGap.eval books) ↔ HasSuprema R := by
  constructor
  · intro all
    by_contra gap
    exact ExactGap.not_dense gap
      ((determines_iff (.inl inferInstance) ExactGap.live ExactGap.zero_safe).mp
        (all (ExactGap.books gap) (ExactGap.exact gap)))
  intro lub _ exactness
  exact ((exact_iff_dense lub ExactGap.live ExactGap.zero_safe).mp exactness).determines
    ExactGap.live

end Rati.LogicalInduction.Universal.Dictionary
