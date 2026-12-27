/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SharedZero

/-!
# Literal zero cost survives in both directions

Every exact free observation through a nonempty order on a
refinement preserving mutual information has a free code on
the original source, at the very same length and order.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}

theorem ExactCodeOn.perfect {h : ν.Push (μ.iid n) z}
    (a : ExactCodeOn h y K r 0) (l : 0 < n)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    HasPerfect x μ := by
  apply (singleRate_zero_iff μ x).mp
  exact le_antisymm (le_of_mul_le_mul_left
    (((refined_bounds h f same).1).trans a.best_bound)
    (Nat.cast_pos.mpr l)) (singleRate_nonneg μ x)

theorem refined_zero_iff {h : ν.Push (μ.iid n) z} (l : 0 < n) (k : 1 ≤ r)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    ExactCodeOn h y K r 0 ↔ ExactCode μ x K n r 0 := by
  classical
  refine ⟨fun a => ?_,fun a => a.refine h f same⟩
  let b := part x Finset.univ
  let c := Set.rangeFactorization b
  obtain ⟨σ,u⟩ := μ.to_range b
  have read (i) : FactorsThrough c (x i) :=
    fun _ _ e => Subtype.ext (visible x _ (Finset.mem_univ i) e)
  have common : info μ x = μ.H c := (perfect_information (a.perfect l f same)).trans
    (μ.H_congr (fun _ _ => ⟨fun a => Subtype.ext a,fun a => congrArg Subtype.val a⟩))
  have d := a.shared_zero k l read common f same
  have e := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp d).2
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  exact exact_on_id.mp ((labelMap_iff g u e read common (fun _ _ _ e => e) le_rfl).mpr
    ((labelMap_iff g u e read common f same).mp a))

theorem masked_zero_iff {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V)
    (l : 0 < n) (k : 1 ≤ r) :
    ExactCodeOn ((μ.iid n).prod_fst (α.prod β)) (masked (words n x)) K r 0 ↔
      ExactCode μ x K n r 0 :=
  refined_zero_iff l k (fun _ _ _ e => congrArg Prod.fst e) (info_masked _ _ _ _).le

theorem masked_orders_iff {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n)) :
    FreeOrders (fun n => ExactCodeOn ((μ.iid n).prod_fst ((α n).prod (β n)))
      (masked (words n x)) K) ↔ FreeOrders (ExactCode μ x K) := by
  constructor <;> intro h R <;> obtain ⟨n,r,l,b,w⟩ := h R
  · exact ⟨n,r,l,b,(masked_zero_iff _ _ l (by omega)).mp w⟩
  exact ⟨n,r,l,b,(masked_zero_iff _ _ l (by omega)).mpr w⟩

theorem masked_literal_fraction_iff {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n)) :
    FreeFraction (fun n => ExactCodeOn ((μ.iid n).prod_fst ((α n).prod (β n)))
      (masked (words n x)) K) ↔ FreeFraction (ExactCode μ x K) := by
  constructor <;> rintro ⟨L,l,h⟩ <;> refine ⟨L,l,fun n r b k => ?_⟩
  · exact (masked_zero_iff _ _ ((Nat.mul_pos l b).trans_le k) b).mp (h n r b k)
  exact (masked_zero_iff _ _ ((Nat.mul_pos l b).trans_le k) b).mpr (h n r b k)

end Rati.Condensation.TwoReader.Experiment
