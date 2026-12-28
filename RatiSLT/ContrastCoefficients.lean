/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ContrastScale
import RatiSLT.CenteredReport

/-! # Uniform asymptotics for the two share coefficients

The reward coefficient can have either sign. Its negative part is
negligible on the scale of the total separation, even for unbounded
latent odds.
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

private theorem shift_error {a b e : ℕ → ℝ} (hb : ∀ᶠ n in atTop, b n ∈ Icc (0 : ℝ) 1)
    (he : Tendsto e atTop (𝓝 1)) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => (b n + a n) * e n - b n) atTop (𝓝 0) := by
  have hh := he.sub_const 1
  rw [sub_self] at hh
  have hi := (bdd_le_mul_tendsto_zero (hb.mono fun _ hn => hn.1)
    (hb.mono fun _ hn => hn.2) hh).add (ha.mul he)
  rw [zero_mul, add_zero] at hi
  exact hi.congr' (Eventually.of_forall fun _ => by ring)

theorem entropyWeight_valid (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    ∀ᶠ n in atTop, entropyWeight (cutoffWidth D V n) (S n) p ∈ Icc (0 : ℝ) 1 :=
  (cutoff_valid ht h hs).mono fun _ hn => entropyWeight_mem hn.1.1 hp _

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem nonnull_profile :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 1) ∧ ∀ᶠ n in atTop,
      nonnullShift P D Y R S n = latentCoefficient D (adjustedAtom D R S) S n * e n := by
  have hh := (signal_equivalent hx hd ht h hs le_rfl).inv₀ one_ne_zero
  simp only [zero_add, Real.rpow_one, div_one, inv_one] at hh
  refine ⟨_, hh, ?_⟩
  filter_upwards [cutoff_valid ht h hs] with n hw
  unfold nonnullShift latentCoefficient
  rw [inv_div]
  change _ = S n / signalScale D (adjustedAtom D R S) S n *
    (signalScale D (adjustedAtom D R S) S n * _ / _)
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hw.2.2.ne']

theorem nonnull_coefficient (hp : 0 < p) :
    Tendsto (fun n => nonnullShift P D Y R S n /
      contrastScale (cutoffWidth D (adjustedAtom D R S) n) (S n) p -
        entropyWeight (cutoffWidth D (adjustedAtom D R S) n) (S n) p) atTop (𝓝 0) := by
  obtain ⟨e, he, hne⟩ := nonnull_profile hx hd ht h hs
  refine (shift_error (entropyWeight_valid ht h hs hp) he (overlap_zero ht h hs hp)).congr' ?_
  filter_upwards [cutoff_valid ht h hs, hs, hne] with n hw hi hn
  rw [hn, mul_div_right_comm, latentCoefficient, signalScale, nonnull_ratio hw.1 hi hp]

theorem reward_coefficient (hp : 0 < p) :
    Tendsto (fun n => branchShift P D Y R S p n /
      contrastScale (cutoffWidth D (adjustedAtom D R S) n) (S n) p -
        (1 - entropyWeight (cutoffWidth D (adjustedAtom D R S) n) (S n) p)) atTop (𝓝 0) := by
  obtain ⟨e, he, hne⟩ := branch_profile hx hd ht h hs hp
  let m (n : ℕ) := entropyWeight (cutoffWidth D (adjustedAtom D R S) n) (S n) p
  have hm : ∀ᶠ n in atTop, m n ∈ Icc (0 : ℝ) 1 := entropyWeight_valid ht h hs hp
  have hb : ∀ᶠ n in atTop, 1 - m n ∈ Icc (0 : ℝ) 1 :=
    hm.mono fun _ hn => ⟨sub_nonneg.mpr hn.2, sub_le_self _ hn.1⟩
  have h₁ := (overlap_log_zero ht h hs hp).sub ((overlap_zero ht h hs hp).div_const p)
  have h₂ := (bdd_le_mul_tendsto_zero (hm.mono fun _ hn => hn.1)
    (hm.mono fun _ hn => hn.2) (price_log_zero ht h hs hp)).div_const p
  have ha := h₁.sub h₂
  simp only [zero_div, sub_zero] at ha
  refine (shift_error hb he ha).congr' ?_
  filter_upwards [cutoff_valid ht h hs, hs, hne] with n hw hi hn
  rw [hn, mul_div_right_comm _ (e n), reward_ratio hw.1 hi hp]
  unfold m
  ring

theorem nonnullShift_zero : Tendsto (nonnullShift P D Y R S) atTop (𝓝 0) := by
  obtain ⟨e, he, hne⟩ := nonnull_profile hx hd ht h hs
  have hh := (coefficient_zero ht h hs).mul he
  rw [zero_mul] at hh
  exact hh.congr' (hne.mono fun _ hn => hn.symm)

end Rati.SLT.DiscountProbe.Local
