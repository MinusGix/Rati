/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DataProcessing
import RatiSLT.Finite
import SLT.VolumeScaling.Comparison

/-!
# Blackwell comparison of singular learning exponents

In a realizable experiment, postprocessing can only shrink the loss. Thus it
enlarges every sublevel set. A sufficient statistic admits a reconstruction
channel, so the comparison holds in both directions.
-/

namespace Rati.SLT

open Rati.Learning SingularLearningTheory MeasureTheory

variable {X Y : Type*} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable {d : ℕ} {K : Channel (Fin d → ℝ) X ℝ} {L : Channel (Fin d → ℝ) Y ℝ}
  {w₀ w : Fin d → ℝ} {μ : Measure (Fin d → ℝ)} {W : Set (Fin d → ℝ)}

/-- SLT excess loss with the observation law at the reference parameter as data. -/
noncomputable def experimentLoss (K : Channel (Fin d → ℝ) X ℝ) (w₀ : Fin d → ℝ) :=
  excessLoss (K w₀).toPMF.toMeasure (fun v => (K v).prob) w₀

theorem experimentLoss_eq_klDiv (h : AbsCont (K w₀) (K w)) :
    experimentLoss K w₀ w = klDiv (K w₀) (K w) := by
  rw [experimentLoss, excessLoss_eq_klDiv_sub _ K.kernel (AbsCont.refl _) h,
    (klDiv_eq_zero_iff (AbsCont.refl _)).mpr rfl, sub_zero]

theorem experimentLoss_le_of_blackwellDominates (hKL : K.BlackwellDominates L)
    (h : AbsCont (K w₀) (K w)) :
    experimentLoss L w₀ w ≤ experimentLoss K w₀ w := by
  obtain ⟨G, rfl⟩ := hKL
  rw [experimentLoss_eq_klDiv h, experimentLoss_eq_klDiv (K := G.comp K) (h.bind G)]
  exact G.klDiv_bind_le _ _ h

/-- Garbling can only lower the learning coefficient. At equal coefficients
it can only increase multiplicity. Both exponents must exist for this comparison. -/
theorem exponents_le_of_blackwellDominates {lamK mK lamL mL : ℝ}
    (hKL : K.BlackwellDominates L) (h : ∀ v ∈ W, AbsCont (K w₀) (K v))
    (hK : HasLLCExponentsOn μ W (experimentLoss K w₀) lamK mK)
    (hL : HasLLCExponentsOn μ W (experimentLoss L w₀) lamL mL) :
    lamL < lamK ∨ (lamL = lamK ∧ mK ≤ mL) :=
  hK.lex_le_of_dominated hL zero_lt_one fun v hv => by
    rw [one_mul]
    exact experimentLoss_le_of_blackwellDominates hKL (h v hv)

/-- A statistic is sufficient here if a parameter-independent channel recovers
the original laws. Recovery is needed only on the parameter region being studied
and at the reference point. The statistic itself may be randomized. -/
theorem hasLLCExponentsOn_iff_of_sufficient {lam m : ℝ}
    (S : Channel X Y ℝ) (R : Channel Y X ℝ)
    (recover : ∀ v ∈ insert w₀ W, (R.comp (S.comp K)) v = K v)
    (h : ∀ v ∈ W, AbsCont (K w₀) (K v)) :
    HasLLCExponentsOn μ W (experimentLoss K w₀) lam m ↔
    HasLLCExponentsOn μ W (experimentLoss (S.comp K) w₀) lam m := by
  have reprocess : (S.comp K).BlackwellDominates (R.comp (S.comp K)) := ⟨R, rfl⟩
  have leKS : ∀ v ∈ W, experimentLoss K w₀ v ≤ 1 * experimentLoss (S.comp K) w₀ v := by
    intro v hv
    have hle := experimentLoss_le_of_blackwellDominates reprocess ((h v hv).bind S)
    have hr : AbsCont ((R.comp (S.comp K)) w₀) ((R.comp (S.comp K)) v) :=
      ((h v hv).bind S).bind R
    rw [experimentLoss_eq_klDiv hr, recover w₀ (Set.mem_insert _ _),
      recover v (Set.mem_insert_of_mem _ hv)] at hle
    rwa [one_mul, experimentLoss_eq_klDiv (h v hv)]
  have leSK : ∀ v ∈ W, experimentLoss (S.comp K) w₀ v ≤ 1 * experimentLoss K w₀ v := by
    intro v hv
    rw [one_mul]
    exact experimentLoss_le_of_blackwellDominates ⟨S, rfl⟩ (h v hv)
  exact ⟨fun hK => hK.of_mutually_dominated zero_lt_one zero_lt_one leKS leSK,
    fun hS => hS.of_mutually_dominated zero_lt_one zero_lt_one leSK leKS⟩

/-- Blackwell equivalence transfers existence and the exact pair of exponents.
Support containment is required only for the original experiment. -/
theorem hasLLCExponentsOn_iff_of_blackwellEquiv {lam m : ℝ}
    (hKL : K.BlackwellDominates L) (hLK : L.BlackwellDominates K)
    (h : ∀ v ∈ W, AbsCont (K w₀) (K v)) :
    HasLLCExponentsOn μ W (experimentLoss K w₀) lam m ↔
    HasLLCExponentsOn μ W (experimentLoss L w₀) lam m := by
  obtain ⟨S, rfl⟩ := hKL
  obtain ⟨R, hR⟩ := hLK
  exact hasLLCExponentsOn_iff_of_sufficient S R (fun v _ => by rw [hR]) h

end Rati.SLT
