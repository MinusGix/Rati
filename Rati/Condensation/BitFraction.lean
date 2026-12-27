/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RepeatableRules
import Rati.Condensation.SeedLength

/-!
# A positive inspection fraction for every repeatable common bit

Neither the channel entries nor any power of the shared bias need
be rational. The same linear threshold works for all lengths and
orders, with a constant depending on the fixed source and channel.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly Marginal
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ} {Q : ℤ[X]}

/-- Even success at arbitrarily sparse orders and lengths implies
success throughout a fixed positive fraction of every long word. -/
theorem bit_fraction_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ FreeOrders (ExactCode μ x K) := by
  refine ⟨FreeFraction.orders,fun a => ?_⟩
  by_cases w : ExactCode μ x K 1 1 0
  · exact ⟨1,zero_lt_one,fun _ _ _ _ => w.one_full _ _⟩
  obtain ⟨Q,i,z,l,b⟩ := a.endpoints u read common w
  obtain ⟨v,g⟩ := (bit_repeat_iff u read common i z l b).mp a
  have h : Consensus.Bias Q (σ.p true) := ⟨i,z,l,b,bit_inside _ _⟩
  obtain ⟨_,_,_,s,y⟩ := short_rules h g
  obtain ⟨L,p,d⟩ := s.rate
  refine ⟨L,p,fun _ _ e k => ?_⟩
  obtain ⟨f,c⟩ := d e k
  exact code_of_sampling u read common v ⟨f,c.pairs⟩ y

/-- A test on the source and the entries of the finite channel. -/
theorem bit_fraction_test (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧
      ((¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) ∨
        ∃ Q : ℤ[X], Irreducible Q ∧ aeval (σ.p true) Q = 0 ∧
          IsUnit (eval 0 Q) ∧ IsUnit (eval 1 Q) ∧
          ∀ e d, RepeatValue Q (σ.p true) (K e d)) :=
  (bit_fraction_iff u read common).trans (bit_channel_orders_iff u read common)

theorem bit_fraction_field_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) :
    FreeFraction (ExactCode μ x K) ↔
      (∃ m, ExactCode μ x K (m + 1) 1 0) ∧ ∀ e d, K e d ∈ repeatField (σ.p true) :=
  (bit_fraction_iff u read common).trans (bit_repeat_field_iff u read common i z l b)

theorem copy_fraction_iff :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      ∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2 :=
  (bit_fraction_iff σ.push_id (fun _ _ _ e => e) (both_info σ)).trans copy_orders_iff

end Rati.Condensation.TwoReader.Experiment
