/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteSample

/-!
# A product bound for a union over nonempty subsets

When the chance of each event decays multiplicatively in the elements
of its index set, summing the bounds only needs one product.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E I : Type} [Fintype E] [Fintype I] (μ : Law E)

theorem subset_bound (q : I → ℝ) (C : ℝ) (P : (I → Bool) → E → Prop)
    (empty : ∀ w, ¬ P (fun _ => false) w)
    (bound : ∀ u, u ≠ (fun _ => false) →
      μ.chance (P u) ≤ C * ∏ i, if u i then q i else 1) :
    μ.chance (fun w => ∃ u, P u w) ≤ C * ((∏ i, (1 + q i)) - 1) := by
  classical
  have sum : (∑ u : I → Bool, (∏ i, if u i then q i else 1)) =
      ∏ i, (1 + q i) := by
    rw [← Fintype.prod_sum (fun i (b : Bool) => if b then q i else 1)]
    simp [add_comm]
  refine le_trans (μ.chance_union P) ?_
  calc
    _ ≤ ∑ u : I → Bool,
        (C * (∏ i, if u i then q i else 1) - if u = (fun _ => false) then C else 0) := by
      apply Finset.sum_le_sum
      intro u _
      by_cases eq : u = fun _ => false
      · subst u
        simp [μ.chance_zero empty]
      simpa [eq] using bound u eq
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,sum]
      simp [mul_sub]

end Rati.Condensation.Law
