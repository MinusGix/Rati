/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteRules
import Rati.Condensation.FiniteSeedLength
import Rati.Condensation.AlgebraicEvents

/-!
# Unbounded free inspection is equivalent to a positive fraction

All alphabets are finite. There are no rationality, algebraicity
or common-part hypotheses in the equivalence. A supplied common
part gives a more explicit test.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ}

theorem FreeOrders.recurring (a : FreeOrders (ExactCode μ x K)) (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) (e : E) (d : D) :
    Recurring σ (K e d) := by
  intro r
  obtain ⟨n,k,l,p,b⟩ := a r
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  exact ⟨m,(b.mono le_rfl (Nat.succ_le_of_lt p)).row_event u read common e d⟩

theorem FreeOrders.constraints (a : FreeOrders (ExactCode μ x K)) (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    (¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) ∨
      Mixed σ ∧ Compares σ (fun z : E × D => K z.1 z.2) := by
  refine or_iff_not_imp_left.mpr fun t => ?_
  obtain ⟨e,d,c,b⟩ := not_not.mp t
  have h := a.recurring u read common
  exact ⟨(h e d).mixed c.ne' b.ne,Compares.of_recurring fun z => h z.1 z.2⟩

/-- A single successful order-one experiment already checks the direct
price and all ordinary row draws. Only the two integral conditions
remain, and neither is needed for a deterministic channel. -/
theorem finite_fraction_test (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ (∃ n, ExactCode μ x K (n+1) 1 0) ∧
      ((¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) ∨
        Mixed σ ∧ Compares σ (fun z : E × D => K z.1 z.2)) := by
  refine ⟨fun a => ⟨a.orders.one,a.orders.constraints u read common⟩,?_⟩
  rintro ⟨w,v⟩
  obtain ⟨y,m,t⟩ := (one_iff_rows u read common).mp w
  rcases v with b|⟨h,c⟩
  · exact ⟨1,zero_lt_one,fun _ _ _ _ => (full_of_no_split y b).one_full _ _⟩
  obtain ⟨_,_,_,a,p,f⟩ := Compares.rules (q := fun e d => K e d) c t Finset.univ
  obtain ⟨L,r,b⟩ := (h.short a p).rate
  refine ⟨L,r,fun _ _ g k => ?_⟩
  obtain ⟨v,d⟩ := b g k
  exact code_of_sampling u read common y ⟨v,d.pairs⟩ (fun e => f e (Finset.mem_univ _))

theorem FreeOrders.fraction_of_common (a : FreeOrders (ExactCode μ x K)) (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) :=
  (finite_fraction_test u read common).mpr ⟨a.one,a.constraints u read common⟩

/-- Every experiment with unbounded free orders supplies its own
perfect common part. -/
theorem FreeOrders.common (a : FreeOrders (ExactCode μ x K)) :
    ∃ (J : Type) (_ : Fintype J) (σ : Law J) (j : E → J), μ.Push σ j ∧
      (∀ i, FactorsThrough j (x i)) ∧ info μ x = μ.H j := by
  classical
  let b := part x Finset.univ
  let j := Set.rangeFactorization b
  obtain ⟨σ,u⟩ := μ.to_range b
  exact ⟨_,_,σ,j,u,fun i _ _ e => Subtype.ext (visible x _ (Finset.mem_univ i) e),
    (perfect_information (direct_zero_iff.mp a.direct).1).trans
      (μ.H_congr (fun _ _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))⟩

theorem FreeOrders.fraction (a : FreeOrders (ExactCode μ x K)) :
    FreeFraction (ExactCode μ x K) := by
  obtain ⟨_,_,_,_,u,r,h⟩ := a.common
  exact a.fraction_of_common u r h

/-- No intermediate regime of arbitrarily large but necessarily
sublinear free orders occurs for a fixed finite experiment. -/
theorem finite_fraction_iff :
    FreeFraction (ExactCode μ x K) ↔ FreeOrders (ExactCode μ x K) :=
  ⟨FreeFraction.orders,FreeOrders.fraction⟩

theorem FreeOrders.algebraic (a : FreeOrders (ExactCode μ x K)) (e : E) (d : D) :
    IsAlgebraic ℚ (K e d) := by
  obtain ⟨_,_,_,_,u,r,h⟩ := a.common
  exact (a.recurring u r h e d).algebraic

theorem finite_copy_fraction_iff :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      ∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2 :=
  finite_fraction_iff.trans copy_orders_iff

end Rati.Condensation.TwoReader.Experiment
