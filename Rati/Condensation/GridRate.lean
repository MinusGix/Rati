/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GridSeed
import Rati.Condensation.ShortSeeds
import Rati.Condensation.ShortBudget
import Rati.Condensation.RowSampling

/-!
# Linear rates for dyadic estimators with exact local means
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal BitMoments

variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {τ : Law Bool} {j : E → J}
    {x : Bool → E → X} {K : Channel E D ℝ} {m : ℕ}

theorem grid_short (g : PowerGrid σ (τ.p true)) (h : σ.DrawsUniform 2) : ShortSeeds σ τ := by
  obtain ⟨L,l,q⟩ := grid_sample g h
  obtain ⟨B,u,b⟩ := budget_size τ
  refine ⟨L * B,by positivity,fun {n r} a c => ?_⟩
  obtain ⟨t,d,v⟩ := b a c
  refine ⟨L*t,?_,q v⟩
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left d (by positivity)

variable {κ : Law D}

theorem short_fraction (h : ShortSeeds σ κ) :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) := by
  obtain ⟨L,l,a⟩ := h.rate
  refine ⟨L,l,fun n r p k => tag_iff.mpr ?_⟩
  obtain ⟨f,v⟩ := a p k
  exact ⟨_,v.pairs⟩

theorem grid_rate (g : PowerGrid σ (τ.p true)) (h : σ.DrawsUniform 2) (m : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r : ℕ}, 1 ≤ r → L * r ≤ n → Supplies σ (τ.iid m) n r := by
  obtain ⟨L,l,a⟩ := ((grid_short g h).draw (τ.iid m).push_id).rate
  refine ⟨L,l,fun {n r} p k => ?_⟩
  obtain ⟨f,v⟩ := a p k
  exact ⟨_,v.pairs⟩

/-- Any sampled label can use a block of target bits at each position. -/
theorem grid_sampling (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (v : directPrice μ x K = 0)
    (g : PowerGrid σ (τ.p true)) (h : σ.DrawsUniform 2)
    (s : ∀ e, ∃ f : (Fin m → Bool) → D, (τ.iid m).mass f = (K e : D → ℝ)) :
    FreeFraction (ExactCode μ x K) := by
  obtain ⟨L,l,a⟩ := grid_rate g h m
  exact ⟨L,l,fun _ _ p k => code_of_sampling u read common v (a p k) s⟩

end Rati.Condensation.TwoReader.Experiment
