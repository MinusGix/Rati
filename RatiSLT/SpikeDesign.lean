/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeRates
import RatiSLT.SpikePosterior

/-! # Comparing information scales in atomic-prior experiments -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℕ → Ω → ℝ} {T : ℕ → ℝ} {a b d : ℝ}

variable {R : ℕ → ℝ} {C : ℝ}

theorem comparable (hr : Tendsto R atTop atTop)
    (he : ∀ᶠ n in atTop, R n ≤ T n ∧ T n ≤ C * R n) (a b : ℝ) :
    (fun n => laplaceScale a b (T n)) =Θ[atTop] (fun n => laplaceScale a b (R n)) := by
  have hp := hr.eventually (eventually_gt_atTop (1 : ℝ))
  have h : T =Θ[atTop] R := order_of_bounds (b := C) zero_lt_one
    (hp.mono fun _ hn => zero_lt_one.trans hn) (by simpa only [one_mul] using he)
  have hl : (fun n => Real.log (T n)) =Θ[atTop] (fun n => Real.log (R n)) := by
    refine order_of_bounds (b := 2) zero_lt_one (hp.mono fun _ hn => Real.log_pos hn) ?_
    filter_upwards [hp, he, hr.eventually (eventually_ge_atTop C)] with n hp hn hc
    have hr := zero_lt_one.trans hp
    rw [one_mul, two_mul, ← Real.log_mul hr.ne' hr.ne']
    exact ⟨Real.log_le_log hr hn.1, Real.log_le_log (hr.trans_le hn.1)
      (hn.2.trans (mul_le_mul_of_nonneg_right hc hr.le))⟩
  have ht := (hp.and he).mono fun _ hn => hn.1.trans_le hn.2.1
  exact (h.rpow (r := -a) (ht.mono fun _ hn => zero_le_one.trans hn.le)
    (hp.mono fun _ hn => zero_le_one.trans hn.le)).mul
    (hl.rpow (r := b - 1) (ht.mono fun _ hn => (Real.log_pos hn).le)
      (hp.mono fun _ hn => (Real.log_pos hn).le))

theorem Rates.change_scale (h : Rates P Y T a b) (hr : Tendsto R atTop atTop)
    (he : ∀ᶠ n in atTop, R n ≤ T n ∧ T n ≤ C * R n) : Rates P Y R a b := by
  have hp := hr.eventually (eventually_gt_atTop (1 : ℝ))
  exact ⟨hp, h.nonneg, h.typical.of_isTheta (comparable hr he a b)
    (h.scale.mono fun _ hn => (laplaceScale_pos hn).le)
    (hp.mono fun _ hn => (laplaceScale_pos hn).le), h.arithmetic.trans (comparable hr he _ _)⟩

theorem Rates.simple (h : Rates P Y T a 1) :
    HasRateInProbability P Y (fun n => T n ^ (-a)) ∧
    (fun n => ∫ ω, Y n ω ∂P) =Θ[atTop] (fun n => (Real.log (T n) / T n) ^ a) := by
  refine ⟨by simpa [laplaceScale] using h.typical, h.arithmetic.trans_eventuallyEq ?_⟩
  filter_upwards [h.scale] with n hn
  have hp := zero_lt_one.trans hn
  rw [laplaceScale, show 1 + a - 1 = a by ring, Real.rpow_neg hp.le,
    Real.div_rpow (Real.log_pos hn).le hp.le, div_eq_inv_mul]

end Rati.SLT.Spike
