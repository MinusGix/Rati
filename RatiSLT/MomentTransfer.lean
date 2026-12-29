/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalReflection

/-! # Intersecting two criteria for identifying a decision

If a target depends only on orders in P and also only on odd
orders, it depends only on odd orders in P. The moment vectors
need not fill a rectangle, so this needs a proof. Interpolate
one small change at a time with the help of two auxiliary laws.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {D : Type*} [MetricSpace D] {F : Population → D} {P Q : ℕ → Prop}

private def addOne (μ ρ : Population) (n : ℕ) :=
  populationMix μ ρ (sub_nonneg.mpr (share_le n)) (share_pos n).le (sub_add_cancel _ _)

private theorem addOne_moment (μ ρ : Population) (n j : ℕ) :
    moment j (addOne μ ρ n) =
      ((n : ℝ) * moment j μ + moment j ρ) / (n+1 : ℝ) := by
  rw [addOne, moment, populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
  unfold share
  field_simp
  ring

private def segment (μ ν : Population) {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i ≤ n) :=
  populationMix μ ν (sub_nonneg.mpr ((div_le_one (by positivity :
    (0 : ℝ) < n)).mpr (Nat.cast_le.mpr hi))) (div_nonneg (Nat.cast_nonneg i)
      (Nat.cast_nonneg n)) (sub_add_cancel _ _)

private theorem segment_moment (μ ν : Population) {n : ℕ} (hn : 0 < n) (i : ℕ)
    (hi : i ≤ n) (j : ℕ) :
    (n : ℝ) * moment j (segment μ ν hn i hi) =
      (n-i : ℝ) * moment j μ + i * moment j ν := by
  rw [segment, moment, populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
  field_simp

/-- Transfer a difference in Q-coordinates that can be realized
by a pair agreeing in P-coordinates. -/
theorem FromMoments.transfer (hP : FromMoments P F) (hQ : FromMoments Q F)
    (hf : Continuous F) {α β : Population}
    (ha : ∀ j, 0 < j → P j → moment j α = moment j β)
    (hb : ∀ j, 0 < j → Q j → moment j μ - moment j ν = moment j α - moment j β) :
    F μ = F ν := by
  have he : ∀ᶠ n in atTop, F (addOne μ β n) = F (addOne ν β n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    let G := fun i hi ρ => addOne (segment μ ν hn i hi) ρ n
    have H (i : ℕ) (hi : i ≤ n) : F (G 0 (Nat.zero_le n) β) = F (G i hi β) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        refine (ih (by omega)).trans (Eq.trans (b := F (G (i+1) hi α)) ?_ ?_)
        · refine hQ _ _ fun j hj hj' => ?_
          unfold G
          rw [addOne_moment, addOne_moment, segment_moment, segment_moment, Nat.cast_succ]
          congr 1
          linarith only [hb j hj hj']
        refine hP _ _ fun j hj hj' => ?_
        unfold G
        rw [addOne_moment, addOne_moment, ha j hj hj']
    have h₀ : segment μ ν hn 0 (Nat.zero_le n) = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [segment, populationMix]
    have h₁ : segment μ ν hn n le_rfl = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [segment, populationMix, div_self (by positivity : (n : ℝ) ≠ 0)]
    simpa only [G, h₀, h₁] using H n le_rfl
  exact tendsto_nhds_unique (((hf.tendsto _).comp (small_share_limit μ β)).congr' he)
    ((hf.tendsto _).comp (small_share_limit ν β))

theorem FromMoments.odd_intersection (hP : FromMoments P F) (ho : FromMoments Odd F)
    (hf : Continuous F) : FromMoments (fun j => P j ∧ Odd j) F := by
  intro μ ν he
  refine hP.transfer ho hf (α := oddMix μ ν) (β := oddMix ν μ) ?_
    (fun j _ hj => (oddMix_odd hj μ ν).symm)
  intro j hj h
  rcases Nat.even_or_odd j with h' | h'
  · exact oddMix_even h' _ _
  exact sub_eq_zero.mp ((oddMix_odd h' μ ν).trans (sub_eq_zero.mpr (he j hj ⟨h, h'⟩)))

end Rati.SLT.DiscountProbe.FreshPanel
