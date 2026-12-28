/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalMean

/-! # Moments conditional on a non-null posterior draw

Generate a record under the null, then sample a parameter from the
posterior. Conditioning this joint law on a non-null draw divides
means by the mean non-null posterior probability.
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

def expectedNonnull (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (n : ℕ) :=
  ∫ ω, nonnull (R n) (S n) (likelihood (D n) (fun i => Y n i ω)) ∂P

def conditionalSignal (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  (∫ ω, signalReport D Y R S p n ω ∂P) / expectedNonnull P D Y R S n

def conditionalReward (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  (∫ ω, fullReport D Y R S p n ω ∂P) / expectedNonnull P D Y R S n

theorem original_pos (h : DominantAtom D (adjustedAtom D R S))
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) : ∀ᶠ n in atTop, 0 < R n := by
  filter_upwards [h.positive, hs] with n hv hi
  exact (adjusted_eq hi R D) ▸ mul_pos hv (adjustment_pos hi _)

theorem conditional_signal (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => conditionalSignal P D Y R S p n / (w n ^ p / (p + 1))) atTop (𝓝 1) := by
  intro w
  have hh := (signal_equivalent hx hd ht h hs hp).div
    (nonnull_equivalent hx hd ht h hs) one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [original_pos h hs, cutoff_valid ht h hs] with n hr hv
  have hs' := hv.2.2
  unfold signalScale signalBoost at hs'
  rw [Pi.div_apply, div_div_div_comm, mul_div_mul_left _ _ hr.ne',
    mul_div_mul_left _ _ hs'.ne', Real.rpow_add_one hv.1.1.ne', div_right_comm _ (p + 1),
    mul_div_cancel_right₀ _ hv.1.1.ne']
  rfl

theorem conditional_reward (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    let V := adjustedAtom D R S
    let w := cutoffWidth D V
    Tendsto (fun n => conditionalReward P D Y R S p n /
      ((w n ^ p / (p + 1) + S n / p) / signalScale D V S n)) atTop (𝓝 1) := by
  intro V w
  have hh := (full_equivalent hx hd ht h hs hp).div
    (nonnull_equivalent hx hd ht h hs) one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [original_pos h hs, cutoff_valid ht h hs] with n hr hv
  rw [Pi.div_apply, div_div_div_comm, mul_div_mul_left _ _ hr.ne',
    mul_comm (1 + S n * _)]
  have hw := hv.1.1
  unfold cutoffWidth at hw ⊢
  rw [mul_div_mul_left _ _ hw.ne']
  rfl

end Rati.SLT.DiscountProbe.Local
