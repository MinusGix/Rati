/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CheckPrice
import Rati.Condensation.RowGap

/-!
# Price bounds for the three outcomes of the rational test
-/

noncomputable section
namespace Rati.Condensation.Weights
open Real Set Rati.Learning

open Function TwoReader TwoReader.Experiment Law
variable {E X D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq X] [Nonempty E]
    {t : Weights E} {x : Bool → E → X} {K : Channel E D ℚ}

abbrev sourceDen (t : Weights E) (x : Bool → E → X) := commonDen (t.componentMass x)

open Filter
variable {n r : ℕ} {F Y : Type} [Fintype F] {ν : Law F}
    {z : F → Fin n → E} {y : Bool → F → Y} {v : ℝ}

/-- A finite lower bound in the middle case. The order threshold
depends only on the input channel, even with extra private randomness. -/
theorem priceClass_spacing (a : t.priceClass x K = .exponential)
    (i : 1 ≤ r) (w : rowDen K ≤ 2 ^ r) (k : r ≤ n)
    {h : ν.Push (t.law.iid n) z}
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (t.law.iid n) (words n x))
    (b : ExactCodeOn h y (asReal K) r v) :
    1 / (2 * ((t.sourceDen x : ℝ) ^ n * (rowDen K : ℝ) ^ r)) ≤ n * v := by
  obtain ⟨no,d,_⟩ := (t.priceClass_exponential x K).mp a
  obtain ⟨σ,u⟩ := t.law.to_range (component x Finset.univ)
  obtain ⟨read,common⟩ := t.component_info x (direct_zero_iff.mp d).1
  have s := (commonDen_iff σ.p.nonneg (t.componentMass_eq x u)).mpr dvd_rfl
  exact (b.row_gap k u read common d f same s ((rowDen_iff K).mpr dvd_rfl)
    (commonDen_pos _) (rowDen_pos K)).resolve_left
      (fun e => no ((t.freeTest_order x K i w).mpr ⟨n,i.trans k,e⟩))

/-- The fraction and exponential constants work simultaneously
for all finite refinements that preserve the mutual information. -/
theorem priceClass_bounds (a : t.priceClass x K = .exponential) :
    ∃ δ c A : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → rowDen K ≤ 2 ^ r → (r : ℝ) ≤ δ * n →
        ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
          {h : ν.Push (t.law.iid n) z} {y : Bool → F → Y},
          (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
          info ν y ≤ info (t.law.iid n) (words n x) →
          ExactCodeOn h y (asReal K) r (A * exp (-(c * n)) / n) ∧
            ∀ {v : ℝ}, ExactCodeOn h y (asReal K) r v →
              1 / (2 * ((t.sourceDen x : ℝ) ^ n * (rowDen K : ℝ) ^ r)) ≤ n * v := by
  obtain ⟨_,d,o⟩ := (t.priceClass_exponential x K).mp a
  obtain ⟨δ,c,A,l,u,m,p,b⟩ := fraction_upper ⟨d,fun i => (o i).elim⟩
  refine ⟨δ,c,A,l,u,m,p,?_⟩
  filter_upwards [b] with n e
  intro r i w k F Y _ ν z h y f same
  have v : r ≤ n := by
    exact_mod_cast k.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) u)
  exact ⟨(e r k).refine h f same,fun g => priceClass_spacing a i w v f same g⟩

theorem priceClass_above (a : t.priceClass x K = .gap) {τ : ℝ} (l : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n → n * τ ≤ r →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        {h : ν.Push (t.law.iid n) z} {y : Bool → F → Y} {v : ℝ},
      (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
      info ν y ≤ info (t.law.iid n) (words n x) → ExactCodeOn h y (asReal K) r v →
      singleRate t.law x + c ≤ v :=
  fraction_gap l (mt fraction_iff.mpr ((t.priceClass_gap x K).mp a))

end Rati.Condensation.Weights
