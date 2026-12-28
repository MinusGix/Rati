/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ComplexAction
import Rati.Condensation.ComparisonRank

/-!
# Arbitrary isolation implies algebraicity

The source itself can have transcendental probabilities. Every event
that survives arbitrarily many inspections has algebraic mass.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E D : Type} [Fintype E] {σ : Law E} {q : D → ℝ}

theorem finite_orbit {x : ℂ} (h : (Set.range (fun i : Aut => i x)).Finite) :
    IsIntegral ℚ x := by
  by_contra v
  have t : Set.range (fun n : ℕ => x + n) ⊆ Set.range (fun i : Aut => i x) := by
    rintro _ ⟨n,rfl⟩
    have l : ¬IsIntegral ℚ (x+n) := fun w => v (by simpa using w.sub (isIntegral_natCast n))
    exact conjugate_action ((minpoly.eq_zero v).trans (minpoly.eq_zero l).symm)
  exact Set.infinite_range_of_injective
    (fun _ _ e => Nat.cast_injective (R := ℂ) (add_left_cancel e)) (h.subset t)

theorem Compares.algebraic (h : Compares σ q) (d : D) :
    IsAlgebraic ℚ (q d) := by
  apply IsIntegral.isAlgebraic
  apply (isIntegral_algebraMap_iff (B := ℂ)).mp
  apply finite_orbit
  exact (h.finite.image (fun y => y d)).subset (by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Set.mem_range_self i,rfl⟩)

theorem Recurring.algebraic {x : ℝ} (h : Recurring σ x) : IsAlgebraic ℚ x :=
  (Compares.of_recurring (q := fun _ : Unit => x) (fun _ => h)).algebraic ()

end Rati.Condensation.Law.Marginal.Arithmetic
