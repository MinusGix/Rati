/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TradeoffStability
import Rati.Learning.PowerGain
import RatiSLT.EntropyCurve
import RatiSLT.ContrastCoefficients

/-! # Share differences on their natural scale

An exact sum of signed contrasts becomes a convex mixture with
asymptotically negligible error. No lower bound on the latent odds
or on the separation between the sampling laws is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {ε : ℝ}

def gainScale (D : Design) (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  contrastScale (cutoffWidth D (adjustedAtom D R S) n) (S n) p

def gainWeight (D : Design) (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  entropyWeight (cutoffWidth D (adjustedAtom D R S) n) (S n) p

def branchGain (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) (u : Ω → ℝ) :=
  weightedMean P u (branchWeight D Y R S 0 n) - weightedMean P u (branchWeight D Y R S p n)

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem gain_decomposition (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      scaledGain P (signalReport D Y R S 0 n) (fullReport D Y R S p n) (gainScale D R S p n) u =
        branchShift P D Y R S p n / gainScale D R S p n * branchGain P D Y R S p n u +
        nonnullShift P D Y R S n / gainScale D R S p n * logContrast P D Y R S n u := by
  filter_upwards [branch_change hx hd ht h hs hp, nonnull_change hx hd ht h hs]
    with n hb hn u hu
  rw [scaledGain, branchGain,
    ← sub_sub_sub_cancel_right _ _ (weightedMean P u (branchWeight D Y R S 0 n)),
    hn _ hu, hb.1 _ hu]
  ring

theorem logContrast_bounded :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u → |logContrast P D Y R S n u| ≤ 2 := by
  filter_upwards [logContrast_mem hx hd ht h hs zero_lt_one] with n hn u hu
  exact (hn u hu).trans (by
    rw [← one_add_one_eq_two]
    exact add_le_add (Real.exp_le_one_iff.mpr (by norm_num)) le_rfl)

theorem nonnull_close (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      |weightedMean P u (signalReport D Y R S 0 n) -
        weightedMean P u (branchWeight D Y R S 0 n)| < ε := by
  filter_upwards [nonnull_change hx hd ht h hs, logContrast_bounded hx hd ht h hs,
    Metric.tendsto_nhds.mp (nonnullShift_zero hx hd ht h hs) _ (half_pos he)]
    with n hn hb hl u hu
  rw [Real.dist_eq, sub_zero] at hl
  rw [hn u hu, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right hl zero_lt_two).trans_eq (div_mul_cancel₀ _ two_ne_zero))

theorem gain_approx (hp : 0 < p) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      |scaledGain P (signalReport D Y R S 0 n) (fullReport D Y R S p n) (gainScale D R S p n) u -
        ((1 - gainWeight D R S p n) * branchGain P D Y R S p n u +
          gainWeight D R S p n * logContrast P D Y R S n u)| < ε := by
  filter_upwards [gain_decomposition hx hd ht h hs hp, logContrast_bounded hx hd ht h hs,
    (branch_lorenz hx hd ht h hs le_rfl hp).order,
    Metric.tendsto_nhds.mp (reward_coefficient hx hd ht h hs hp) _ (half_pos he),
    Metric.tendsto_nhds.mp (nonnull_coefficient hx hd ht h hs hp) _ (half_pos (half_pos he))]
    with n hn hb ho ha hc u hu
  rw [Real.dist_eq, sub_zero] at ha hc
  have hg : |branchGain P D Y R S p n u| ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := ho.first.mem hu
    obtain ⟨h₃, h₄⟩ := ho.second.mem hu
    rw [branchGain, abs_le]
    constructor <;> linarith only [h₁, h₂, h₃, h₄]
  rw [hn _ hu, add_sub_add_comm, ← sub_mul, ← sub_mul]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  refine (add_lt_add ((mul_le_of_le_one_right (abs_nonneg _) hg).trans_lt ha)
    ((mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hc zero_lt_two))).trans_eq ?_
  ring

end Rati.SLT.DiscountProbe.Local
