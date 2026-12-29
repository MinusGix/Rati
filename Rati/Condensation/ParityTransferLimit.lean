/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicRecovery
import Rati.Learning.ReadoutApproximation

/-!
# Certifying a public experiment with one observable prediction

The observation alphabet can grow with word length. Allow an
error in reproducing the observation from the reference bit.
In the limit, one prediction test, one full-support information
test and all bounded decision tests are equivalent.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning
open Channel TwoState Rati.Math
open Filter
open scoped Topology

variable (n : Noise) {Y : Type} [Fintype Y] [Nonempty Y]
    (K : Channel (Bool × Bool) Y ℝ) (i : Bool)

omit [Nonempty Y] in
theorem prediction_gap :
    shortfall n i K = (bitChannel n).bayesValue (prior n) (predict i) -
      K.bayesValue (prior n) (predict i) := by
  have b := shortfall_bit n i
  unfold shortfall at *
  linarith only [b]

theorem shortfall_bounds :
    shortfall n i K ∈ Icc (-(bitChannel n).deficiency K) (K.deficiency (bitChannel n)) := by
  rw [prediction_gap]
  exact ⟨by rw [neg_le,neg_sub]
            exact bayes_le_deficiency _ _ _ (predict_unit i),
    bayes_le_deficiency _ _ _ (predict_unit i)⟩

/-- A finite, possibly more informative record. No code or price
hypothesis is needed if the one-sided simulation error is known. -/
theorem transfer_approx {ε : ℝ} (h : (bitChannel n).deficiency K ≤ ε) :
    (1 - n.p) * K.deficiency (bitChannel n) ≤
      (1 - n.p) * ε + ceiling n (shortfall n i K + ε) := by
  obtain ⟨G,l,r⟩ := best_readout (bitChannel n) K
  have v := available n G
  have a : shortfall n i (G.comp (bitChannel n)) ≤ shortfall n i K + ε := by
    unfold shortfall
    linarith only [(bayes_le_deficiency _ K (prior n) (predict_unit i)).trans (l.trans h)]
  have b := Tent.meeting_mono (span_pos n) (shortfall_range n v i).1 a
  have d := (deficiency_triangle K (G.comp (bitChannel n)) (bitChannel n)).trans
    (add_le_add (r.trans h) le_rfl)
  exact (mul_le_mul_of_nonneg_left d (mass_pos n).le).trans
    ((mul_add _ _ _).trans_le (add_le_add le_rfl ((transfer n v i).2.trans b)))

theorem transfer_linear {ε : ℝ} (h : (bitChannel n).deficiency K ≤ ε) :
    (1 - n.p) * K.deficiency (bitChannel n) ≤
      (1 - n.p) * ε + 2 * (shortfall n i K + ε) :=
  (transfer_approx n K i h).trans (add_le_add le_rfl (ceiling_bound n
    (by linarith only [(shortfall_bounds n K i).1,h])))

variable {I : ℕ → Type} [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    {F : ∀ k, Channel (Bool × Bool) (I k) ℝ}
    (a : Tendsto (fun k => (bitChannel n).deficiency (F k)) atTop (𝓝 0))

include a

theorem limit_iff_guess :
    LimitExperiment F (bitChannel n) ↔
      Tendsto (fun k => (F k).bayesValue (prior n) (predict i)) atTop (𝓝 (1 - n.p)) := by
  constructor
  · intro h
    have q : (bitChannel n).bayesValue (prior n) (predict i) = 1 - n.p :=
      (sub_eq_zero.mp (shortfall_bit n i)).symm
    rw [← q]
    exact h.bayes (prior n) (predict_unit i)
  intro h
  refine ⟨?_,a⟩
  have u := ((a.const_mul (1 - n.p)).add
    (((h.const_sub (1 - n.p)).add a).const_mul 2)).div_const (1 - n.p)
  simp only [sub_self,mul_zero,add_zero,zero_div] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => deficiency_nonneg) fun k => ?_
  rw [le_div_iff₀ (mass_pos n),mul_comm]
  exact transfer_linear n (F k) i le_rfl

/-- The information test can use a different prior from the
prediction test, provided it gives positive weight to each pair. -/
theorem guess_iff_info {μ : ProbDist (Bool × Bool) ℝ} (hp : ∀ z, 0 < μ z) :
    Tendsto (fun k => (F k).bayesValue (prior n) (predict i)) atTop (𝓝 (1 - n.p)) ↔
      Tendsto (fun k => mutualInfo μ (F k)) atTop (𝓝 (mutualInfo μ (bitChannel n))) :=
  (limit_iff_guess n i a).symm.trans (limit_iff_info_of_approx a hp)

end Rati.Condensation.NoisyParity.Words.Public
