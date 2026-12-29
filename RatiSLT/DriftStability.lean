/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BoundarySchedule
import RatiSLT.SettledReports

/-! # Exactly which reports are stable under drift?

For a probe rule gathering infinite information under fair actions,
a continuous report settles under every predictable approach to the
boundary if and only if the prior tail share converges or the two
endpoint rewards give the same payoff. Arbitrarily small monotone
drifts already test necessity.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open ProductModel ProductModel.Edge ScaleIdentity SignRule Tail
open scoped ENNReal Topology

variable {H : ProbePlan} {μ : Measure ℝ} {a b r p u σ ε : ℝ}
  {U V : ℕ → ℝ} {g : ℝ → ℝ} {j : ℕ} {s : Stream}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {J : ProbePlan}

theorem Follows.ae_moving_finite (hx : Follows P (H.varying J) 1 X) (hv : J.Bounded) :
    ∀ᵐ ω ∂P, ¬ H.Growing X ω → ∃ z, H.FinitePath 0 X ω z := by
  have he := (follows_fair fair_sample H).ae_finite
  have hb (i : ℕ) (a : Row i) : |(H.varying J).pick i a * 1| ≤ 1 * |H.pick i a| := by
    rw [varying, mul_one, one_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv _ _)
  have hh := hx.preserves_stream.quasiMeasurePreserving.ae ((finite_fair_iff hb _).mpr he)
  filter_upwards [hh] with ω h ht
  obtain ⟨z, hz⟩ := h ht
  exact ⟨z, (H.finite_iff X ω).mp ht, hz.limit⟩

/-- A finite-information path is always included. With growing
information, require an approach in squared-probe weighted mean. -/
def StableUnderDrift (H : ProbePlan) (μ : Measure ℝ) (g : ℝ → ℝ) :=
  ∀ J : ProbePlan, J.Bounded → ∀ᵐ s ∂(H.varying J).actionLaw 1,
    (H.Growing coord s → ∃ u : ℝ, |u| ≤ 1 ∧ priorRadius μ ≤ |u| ∧
      H.Approaches J coord s u) → H.Settles coord s μ g

def StableFromBelow (H : ProbePlan) (μ : Measure ℝ) (g : ℝ → ℝ) (σ ε : ℝ) :=
  ∀ U, FromBelow U (priorRadius μ) ε →
    ∀ᵐ s ∂H.driftLaw (fun i => σ * U i), H.Settles coord s μ g

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
  (hp : 0 < priorRadius μ) (hg : Continuous g)
include hμ hp hg

theorem stable_of_tail (hb : H.Bounded)
    (hc : (∃ p, Balanced μ p) ∨ g (priorRadius μ) = g (-priorRadius μ)) :
    H.StableUnderDrift μ g := by
  intro J hj
  have hx := follows_actionLaw (H.varying J) 1
  filter_upwards [hx.ae_moving_finite hj, hx.ae_moving_endpoints hb] with s hf hh ha
  by_cases h : H.Growing coord s
  · obtain ⟨u, hu, hr, hv⟩ := ha h
    obtain ⟨a, b, he⟩ := hh h u hu hv μ inferInstance hμ hp hr
    apply (he.settles_iff hg).mpr
    rcases hc with ⟨p, hb⟩ | heq
    · obtain ⟨hl, ht⟩ := (balanced_iff hp).mp hb
      exact Or.inl (he.ordered.antisymm (he.bounds.2.trans
        ((ht.trans hl.symm).le.trans he.bounds.1)))
    exact Or.inr heq
  obtain ⟨z, hz⟩ := hf h
  exact hz.continuous_settles hμ (by norm_num) hg

omit [IsFiniteMeasure μ] hg in
theorem StableUnderDrift.from_below (h : H.StableUnderDrift μ g) (hσ : |σ| = 1) (ε : ℝ) :
    H.StableFromBelow μ g σ ε := by
  intro U hU
  filter_upwards [h (fixed (fun i => σ * U i)) (hU.bounded hμ hσ)] with s hs
  have he : |σ * priorRadius μ| = priorRadius μ := by
    rw [abs_mul, hσ, one_mul, abs_of_pos hp]
  exact hs fun ht => ⟨σ * priorRadius μ, he.le.trans (priorRadius_mem hμ).2, he.ge,
    ht.approaches (hU.limit.const_mul σ)⟩

theorem StableFromBelow.criterion (h : H.StableFromBelow μ g σ ε)
    (hb : H.Bounded) (ht : H.FairGrowth) (hσ : |σ| = 1) (he : 0 < ε) :
    (∃ p, Balanced μ p) ∨ g (priorRadius μ) = g (-priorRadius μ) := by
  obtain ⟨U, hU, hh⟩ := sharp_tail_range hμ hb ht hσ hp he
  obtain ⟨s, hs, hx⟩ := (hh.and (h U hU)).exists
  exact ((hs.settles_iff hg).mp hx).imp_left fun h =>
    ⟨_, (balanced_iff hp).mpr ⟨rfl, h.symm⟩⟩

theorem drift_iff (hb : H.Bounded) (ht : H.FairGrowth) :
    H.StableUnderDrift μ g ↔
      (∃ p, Balanced μ p) ∨ g (priorRadius μ) = g (-priorRadius μ) :=
  ⟨fun h => (h.from_below hμ hp (by simp : |(1 : ℝ)| = 1) 1).criterion hμ hp hg hb ht
    (by simp) zero_lt_one, stable_of_tail hμ hp hg hb⟩

theorem from_below_iff (hb : H.Bounded) (ht : H.FairGrowth) (hσ : |σ| = 1) (he : 0 < ε) :
    H.StableFromBelow μ g σ ε ↔
      (∃ p, Balanced μ p) ∨ g (priorRadius μ) = g (-priorRadius μ) :=
  ⟨fun h => h.criterion hμ hp hg hb ht hσ he,
    fun h => (stable_of_tail hμ hp hg hb h).from_below hμ hp hσ ε⟩

end Rati.SLT.DiscountProbe.ProbePlan
