/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelMap

/-!
# Necessary conditions for literally free observations

One nonempty test already forces direct price zero when
a shared fact accounts for all mutual information.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}

theorem direct_shared (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    directPrice μ x (μ.push_id.observe j) = 0 := by
  have c (i) : μ.given j (x i) = 0 := (μ.given_zero_iff _ _).mpr (read i)
  rw [direct_observe,price]
  simp only [comp_id,objective,common,c,add_zero,sub_self,max_self,
    (μ.given_zero_iff j id).mpr (fun _ _ e => congrArg j e)]

omit [Fintype J] in
theorem ExactCodeOn.shared_zero [Finite J] {h : ν.Push (μ.iid n) z} (a : ExactCodeOn h y K r 0)
    (k : 1 ≤ r) (l : 0 < n)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    directPrice μ x K = 0 := by
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  let _ := Fintype.ofFinite J
  have v := (direct_zero_iff.mp (direct_shared read common)).1
  have a' := (a.mono le_rfl k).common_loss v g l f same
  rw [Nat.cast_one,one_mul,mul_zero] at a'
  exact ((commonLoss_nonpos_iff v g).mp a').1

def FreeFraction (codes : ℕ → ℕ → ℝ → Prop) :=
  ∃ L : ℕ, 0 < L ∧ ∀ n r : ℕ, 1 ≤ r → L * r ≤ n → codes n r 0

theorem FreeFraction.one {codes : ℕ → ℕ → ℝ → Prop} (h : FreeFraction codes) :
    ∃ n : ℕ, 0 < n ∧ codes n 1 0 := by
  obtain ⟨L,l,p⟩ := h
  exact ⟨L,l,p L 1 le_rfl (mul_one _).le⟩

def FreeOrders (codes : ℕ → ℕ → ℝ → Prop) :=
  ∀ R : ℕ, ∃ n r : ℕ, 0 < n ∧ R < r ∧ codes n r 0

theorem FreeFraction.orders {codes : ℕ → ℕ → ℝ → Prop} (h : FreeFraction codes) :
    FreeOrders codes := by
  obtain ⟨L,l,p⟩ := h
  exact fun R => ⟨L*(R+1),R+1,by positivity,Nat.lt_succ_self _,p _ _ (by omega) le_rfl⟩

theorem ExactCode.one_full (a : ExactCode μ x K 1 1 0) (n r : ℕ) :
    ExactCode μ x K n r 0 := by
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  exact (exact_product x g t n r).mono ((exact_full_iff x g t zero_lt_one).mp a) le_rfl

end Rati.Condensation.TwoReader.Experiment
