/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingCriterion
import Rati.Condensation.FittingEnvelope
import Rati.Condensation.WeightedArchive
import Rati.Condensation.UniformArchive

/-!
# Agreement of the local prices of a decision archive

The test for sub-square-root fitting is exact. Passing it
controls the cost of the same tables at every source law,
including refinements invisible to the encoder.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

open Fitting Filter Topology

variable [Nonempty D]

theorem design_nonneg (x : Bool → E → X) (K : Channel E D ℝ)
    (a : 0 ≤ t) (P : ProbDist E ℝ) : 0 ≤ designPrice x K t P := by
  obtain ⟨G,_,ρ,z,h⟩ := realize P
  rw [design_mass x K t ρ z h]
  exact (Region.nonneg (least_price _ _ _ a).1).1

theorem design_criterion (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) :
    SmallBias (designPrice x K t) ↔ ∀ P, Agrees (designPrice x K t) P :=
  criterion (Fitting.design_envelope x K a) (design_nonneg x K a)

theorem design_dichotomy (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) :
    ¬ SmallBias (designPrice x K t) ↔ ∃ P, RootGap (designPrice x K t) P :=
  dichotomy (Fitting.design_envelope x K a) (design_nonneg x K a)

theorem DesignTable.bias_bound (h : DesignTable x K t f R)
    (ν : Law F) (p : F → E) {P : ProbDist E ℝ} (e : ν.mass p = P.prob) :
    objective (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p) ≤
      n * minimumPrice ν (fun i => x i ∘ p) (onStates K p) t +
        bias (designPrice x K t) P n + designFee (Fintype.card E) (Fintype.card D) n := by
  have u : (ν.iid n).mass (word n p) = (P.iid n).prob := by
    funext w
    rw [iid_mass,e]
    exact (ProbDist.iid_apply P n w).symm
  rw [bias,design_mass x K t ν p e,← expect_mass _ _ u,add_sub_cancel,
    objective_eq_maxExcess,← account_le]
  exact h.account_image ν p

theorem uniform_design (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (u : ∀ P, Agrees (designPrice x K t) P) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (f : Sample E n → Sample E n)
      (R : Channel (Sample E n × Fin n) D ℝ), DesignTable x K t f R →
        ∀ (F : Type) [Fintype F] (ν : Law F) (p : F → E),
          let y := fun i => x i ∘ p
          let cost := n * minimumPrice ν y (onStates K p) t
          objective (ν.iid n) (words n y) (f ∘ word n p) ∈
            Icc cost (cost + ε * √(n:ℝ)) := by
  classical
  obtain ⟨C,k⟩ := (design_criterion x K a).mpr u (ε/2) (half_pos e)
  let N := Fintype.card E
  let d := Fintype.card D
  have pos : 0 < N * (N*d + 3 : ℝ) + 1 := by positivity
  filter_upwards [log_affine_below_root pos (C + (1 + 2 * log (N*d+3:ℝ))) (half_pos e)]
    with n r
  intro _ f R h F _ ν p y cost
  let P := ν.p.map p
  have m : ν.mass p = P.prob := by funext i; simp [P,Law.mass,ProbDist.map_apply]
  refine ⟨h.lower a ν p,(h.bias_bound ν p m).trans ?_⟩
  have b := weightedFee_bound N d n
  unfold weightedFee at b
  change cost + bias _ P n + designFee N d n ≤ _
  linarith only [k P n,b,r]

end Rati.Condensation.TwoReader.Histogram
