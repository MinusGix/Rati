/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingFactor
import RatiSLT.ModelEffectProfile

/-! # Moving atom odds determine the latent weight scale for the mean

Writing J = t / log(√t r), the fractional change in the arithmetic
mean is approximated by 3Jρ / (4 + 3Jρ). The relative error vanishes
uniformly for all nonnegative latent odds ρ.
-/

noncomputable section
namespace Rati.SLT.ModelEffect
open Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {Y S V U T : ι → ℝ} {A : ι → ℝ → ℝ}

theorem uniform_scaled
    (h : ∀ᶠ i in L, ∀ ρ ≥ 0, Bounds (Y i) (A i ρ) (S i) ρ (U i))
    (hu : Tendsto (fun i => (1 + 2 * U i) * (Y i / S i)) L (𝓝 0))
    (ht : ∀ᶠ i in L, 0 < T i) (hv : ∀ᶠ i in L, 0 < V i)
    (he : Tendsto (fun i => T i * (Y i / S i) / V i) L (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ ρ ≥ 0, |change (Y i) (A i ρ) - fraction (T i * ρ) (V i)| ≤
      ε * fraction (T i * ρ) (V i) := by
  have hp : ∀ᶠ i in L, 0 < V i / T i := (hv.and ht).mono fun _ hi => div_pos hi.1 hi.2
  have he' : Tendsto (fun i => Y i / S i / (V i / T i)) L (𝓝 1) := by
    refine he.congr fun _ => ?_
    rw [div_div_eq_mul_div, mul_comm]
  filter_upwards [uniform_relative h hu hp he' hε, ht] with i hi hti ρ hρ
  have hh := fraction_scale (y := V i) (s := T i) ρ hti
  rw [mul_div_cancel_left₀ _ hti.ne'] at hh
  rw [hh]
  exact hi ρ hρ

end Rati.SLT.ModelEffect

namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S : ℕ → ℝ} {p c : ℝ}
open SingularLearningTheory
open ModelEffect

theorem moving_negligible (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    Tendsto (fun n => (1 + 2 * atomAllowance (atomPrecision D R n)) *
      (expectedRisk P D Y n (R n) 0 / expectedSlab P D Y n (R n))) atTop (𝓝 0) := by
  have hh := (atomAllowance_zero.comp (h.window ht).narrows).mul (risk_per_slab hx hd ht h)
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [(h.window ht).basic] with n hn
  rw [Function.comp_apply, ← mul_assoc, div_mul_cancel₀ _ (zero_lt_one.trans hn.2.1).ne']

theorem moving_uniform (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ ≥ 0,
      |arithmeticEffect P D Y n (R n) ρ - fraction (atomPrecision D R n * ρ) (2 / 3)| ≤
        ε * fraction (atomPrecision D R n * ρ) (2 / 3) := by
  have he := (risk_per_slab hx hd ht h).div_const (2 / 3)
  rw [div_self (by norm_num : (2 / 3 : ℝ) ≠ 0)] at he
  exact uniform_scaled (A := fun n => expectedRisk P D Y n (R n))
    (moving_bounds hx hd ht h) (moving_negligible hx hd ht h)
    ((h.window ht).basic.mono fun _ hn => zero_lt_one.trans hn.2.1)
    (Eventually.of_forall fun _ => by norm_num) he hε

theorem moving_profile (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n) -
      fraction (atomPrecision D R n * S n) (2 / 3)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [moving_uniform hx hd ht h (half_pos hε), hs, (h.window ht).basic]
    with n hn hsn hj
  rw [Real.dist_eq, sub_zero]
  exact (hn _ hsn).trans_lt ((mul_le_of_le_one_right (half_pos hε).le
    (fraction_mem (mul_nonneg (zero_le_one.trans hj.2.1.le) hsn) (by norm_num)).2).trans_lt
      (half_lt_self hε))

theorem moving_limit_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hc : 0 ≤ c) :
    Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n)) atTop (𝓝 (3 * c / (4 + 3 * c))) ↔
      Tendsto (fun n => atomPrecision D R n * S n) atTop (𝓝 c) := by
  have hp : 0 < (2 / 3 : ℝ) := by norm_num
  have hh := moving_profile hx hd ht h hs
  have hv := fraction_limit_iff (V := fun _ : ℕ => 2 / 3) (Eventually.of_forall fun _ => hp)
    ((hs.and (h.window ht).basic).mono fun _ hn =>
      mul_nonneg (zero_le_one.trans hn.2.2.1.le) hn.1) (div_nonneg hc hp.le)
  rw [show c / (2 / 3) / (2 + c / (2 / 3)) = 3 * c / (4 + 3 * c) by field_simp; ring] at hv
  constructor
  · intro he
    have ht' := hv.mp (by simpa only [sub_sub_cancel, sub_zero] using he.sub hh)
    have ht'' := ht'.mul_const (2 / 3 : ℝ)
    rw [div_mul_cancel₀ _ hp.ne'] at ht''
    exact ht''.congr (fun _ => div_mul_cancel₀ _ hp.ne')
  · intro he
    simpa only [sub_add_cancel, zero_add] using hh.add (hv.mpr (he.div_const (2 / 3)))

theorem moving_one_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n)) atTop (𝓝 1) ↔
      Tendsto (fun n => atomPrecision D R n * S n) atTop atTop := by
  have hp : 0 < (2 / 3 : ℝ) := by norm_num
  have hh := moving_profile hx hd ht h hs
  have hv := fraction_one_iff (Z := fun _ : ℕ => 2 / 3) (Eventually.of_forall fun _ => hp)
    ((hs.and (h.window ht).basic).mono fun _ hn =>
      mul_nonneg (zero_le_one.trans hn.2.2.1.le) hn.1)
  constructor
  · intro he
    have ht' := hv.mp (by simpa only [sub_sub_cancel, sub_zero] using he.sub hh)
    simpa only [div_mul_cancel₀ _ hp.ne'] using ht'.atTop_mul_const hp
  · intro he
    simpa only [sub_add_cancel, zero_add] using hh.add (hv.mpr (he.atTop_div_const hp))

end Rati.SLT.DiscountProbe.Local
