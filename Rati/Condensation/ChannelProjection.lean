/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactProjection
import Rati.Condensation.ProjectionInformation
import Rati.Condensation.BlockMasks

/-!
# A channel formula for the exact price on hidden states

Subtracting the mutual information of the target makes the
price invariant under coarsening the source, provided that
both reports survive. A positive error budget allows changing
the target first and then applying the same identity.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E Z G F B X D : Type} [Fintype E] [Fintype Z] [Fintype G] [Fintype F] [Fintype D]
    {μ : Law E} {ρ : Law Z} {ω : Law G} {ν : Law F}
    {r : Z → E} {u : G → Z} {t : G → D} {x : Bool → E → X} {v : ℝ}
    {K : Channel Z D ℝ} [Nonempty D]

theorem projection_cost (x : Bool → E → X) (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    minimumPrice ρ (fun i => x i ∘ r) K 0 =
      minimumPrice μ x (K.comp p.conditional) 0 + loss p K := by
  obtain ⟨G,i,ω,u,t,h,rfl⟩ := ρ.realize_channel K
  rw [← h.observe_projection p,loss_observe p h t]
  exact price_projection x p h t

theorem projection_balance (x : Bool → E → X) (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    minimumPrice ρ (fun i => x i ∘ r) K 0 - mutualInfo ρ.p K =
      minimumPrice μ x (K.comp p.conditional) 0 - mutualInfo μ.p (K.comp p.conditional) := by
  rw [projection_cost x p,loss]
  ring

theorem projection_exact (x : Bool → E → X) (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    ExactAt ρ (fun i => x i ∘ r) K v ↔
      ExactAt μ x (K.comp p.conditional) (v - loss p K) := by
  rw [← price_exact,← price_exact,projection_cost x p,le_sub_iff_add_le]

theorem projection_bound (x : Bool → E → X) (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    singleRate μ x + loss p K ≤ minimumPrice ρ (fun i => x i ∘ r) K 0 := by
  rw [projection_cost x p]
  exact add_le_add (floor_le (least_price μ x _ (le_refl 0)).1) le_rfl

theorem projection_floor (x : Bool → E → X) (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    ExactAt ρ (fun i => x i ∘ r) K (singleRate μ x) ↔
      (∀ z w, r z = r w → K z = K w) ∧ ExactAt μ x (K.comp p.conditional) (singleRate μ x) := by
  rw [← loss_iff p K,projection_exact x p]
  constructor
  · intro h
    have a := floor_le (region_zero.mpr (exact_iff_dominated.mp h))
    exact ⟨le_antisymm (by linarith only [a]) (loss_nonneg p K),
      h.mono (sub_le_self _ (loss_nonneg p K))⟩
  rintro ⟨l,e⟩
  rwa [l,sub_zero]

/-- For nonzero tolerance, optimize over channels on the original
target alphabet before projecting. The minimizing channel exists. -/
theorem projection_tolerance (x : Bool → E → X) (p : ρ.Push μ r) (K : Channel Z D ℝ)
    {a : ℝ} (b : 0 ≤ a) :
    IsLeast {v | ∃ L : Channel Z D ℝ, (∀ z, tvDist (K z) (L z) ≤ a) ∧
      v = minimumPrice μ x (L.comp p.conditional) 0 + loss p L}
        (minimumPrice ρ (fun i => x i ∘ r) K a) := by
  have t := least_price ρ (fun i => x i ∘ r) K b
  have s (L : Channel Z D ℝ) (l : ∀ z, tvDist (K z) (L z) ≤ a) :
      minimumPrice ρ (fun i => x i ∘ r) K a ≤ minimumPrice ρ (fun i => x i ∘ r) L 0 :=
    t.2 (region_iff_exact.mpr ⟨L,price_exact.mp le_rfl,l⟩)
  constructor
  · obtain ⟨L,e,f⟩ := Region.realize t.1
    exact ⟨L,f,(le_antisymm (s L f) (price_exact.mpr e)).trans (projection_cost x p L)⟩
  rintro _ ⟨L,l,rfl⟩
  rw [← projection_cost x p]
  exact s L l

end Rati.Condensation.TwoReader.Experiment
