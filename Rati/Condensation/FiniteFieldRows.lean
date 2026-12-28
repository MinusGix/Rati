/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SourceField
import Rati.Condensation.RepeatOrders
import Rati.Condensation.FiniteFraction

/-!
# One field for all repeatable rows

The source can have transcendental probabilities. Nevertheless,
the same finite extension of the rationals works for every requested
alphabet and every repeatable channel.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {κ : Law D} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ}

theorem finite_fraction_field_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ (∃ n, ExactCode μ x K (n+1) 1 0) ∧
      ((¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) ∨ Mixed σ) ∧
      ∀ e d, K e d ∈ sourceField σ := by
  refine ⟨fun h => ⟨h.orders.one,(h.orders.constraints u read common).imp_right And.left,
    fun e d => (h.orders.recurring u read common e d).field⟩,?_⟩
  rintro ⟨w,t,v⟩
  exact (finite_fraction_test u read common).mpr
    ⟨w,t.imp_right fun m => ⟨m,compares_of_field fun z => v z.1 z.2⟩⟩

theorem finite_tag_field_iff [Nontrivial D] :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) ↔
      Mixed σ ∧ Draws σ κ ∧ ∀ d, κ.p d ∈ sourceField σ := by
  rw [finite_tag_test,Admits,or_iff_right (not_subsingleton D)]
  exact and_congr_right fun _ => and_congr_right fun a => compares_iff a.mem

theorem finite_copy_field_iff [Nontrivial J] :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      Mixed σ ∧ ∀ j, σ.p j ∈ sourceField σ := by
  have a : Draws σ σ := ⟨1,_,σ.iid_at 1 0⟩
  rw [finite_tag_field_iff,and_iff_right a]

/-- Once the common letter can copy itself on a pair, every
successful one-position channel works at a positive fraction. -/
theorem finite_fraction_iff_one (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (a : ∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2) :
    FreeFraction (ExactCode μ x K) ↔ ∃ n, ExactCode μ x K (n+1) 1 0 :=
  finite_fraction_iff.trans (repeat_iff_one u read common a)

end Rati.Condensation.TwoReader.Experiment
