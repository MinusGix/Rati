/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReader
import Rati.Condensation.BinaryBounds

/-! # Entropy of binary events conditional on a finite report -/

noncomputable section
namespace Rati.Condensation.Law

variable {E X : Type} [Fintype E] (μ : Law E)

theorem H_sum [Fintype X] (f : E → X) :
    μ.H f = ∑ x, Real.negMulLog (μ.mass f x) := by
  rw [H, ← μ.group_on f Finset.univ (fun _ => Finset.mem_univ _) (fun a => -Real.log (μ.mass f a))]
  simp [Real.negMulLog]

theorem H_binary (s : E → Bool) : μ.H s = Real.binEntropy (μ.mass s true) := by
  have total : μ.mass s false = 1 - μ.mass s true := by
    rw [eq_sub_iff_add_eq, ← μ.p.sum_eq_one, mass, mass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    cases s w <;> simp
  rw [μ.H_sum, Fintype.sum_bool, total, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem given_binary [Fintype X] (s : E → Bool) (x : E → X) (r : X → ℝ)
    (h : ∀ a, μ.mass (fun w => (s w, x w)) (true, a) = μ.mass x a * r a) :
    μ.given s x = ∑ a, μ.mass x a * Real.binEntropy (r a) := by
  have other (a : X) : μ.mass (fun w => (s w, x w)) (false, a) =
      μ.mass x a * (1 - r a) := by
    rw [mul_sub, mul_one, ← h, eq_sub_iff_add_eq]
    simp only [mass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : s w = true <;> by_cases e : x w = a <;> simp [he, e]
  rw [given, H_sum, H_sum, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [h, other, Real.negMulLog_mul, Real.negMulLog_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

end Rati.Condensation.Law
