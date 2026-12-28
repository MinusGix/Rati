/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedMean

/-! # Which records carry the three-model mean?

A data-independent adjusted null weight determines a single score
scale. The tilted law is asymptotically a convex combination of the
two direct laws on that scale, uniformly over record selection rules.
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

def rewardRadius (j : ℝ) := √(2 / j)

def combinedShare (j ρ p : ℝ) := mixingShare (momentScale j p) (momentScale j 0) (ρ / p)

section
variable {j ρ : ℝ}

theorem momentScale_eq (hj : 0 < j) (p : ℝ) :
    momentScale j p = rewardRadius j * (rewardRadius j ^ p / (p + 1)) := by
  have ht : 0 < 2 / j := by positivity
  rw [momentScale, rewardRadius, Real.sqrt_eq_rpow, ← mul_div_assoc,
    ← Real.rpow_mul ht.le, ← Real.rpow_add ht, show (p + 1) / 2 = 1 / 2 + 1 / 2 * p by ring]

theorem combinedScale_eq (hj : 0 < j) (ρ p : ℝ) :
    combinedScale j ρ p = rewardRadius j * (rewardRadius j ^ p / (p + 1) + ρ / p) := by
  rw [combinedScale, momentScale_eq hj p, momentScale_eq hj 0, Real.rpow_zero, zero_add,
    div_one, mul_one, mul_add, mul_comm (ρ / p)]

theorem combinedShare_eq (hj : 0 < j) (ρ p : ℝ) :
    combinedShare j ρ p = (ρ / p) / (rewardRadius j ^ p / (p + 1) + ρ / p) := by
  have hw : 0 < rewardRadius j := by unfold rewardRadius; positivity
  change (ρ / p) * momentScale j 0 / combinedScale j ρ p = _
  rw [combinedScale_eq hj, momentScale_eq hj 0, Real.rpow_zero, zero_add, div_one, mul_one,
    mul_comm (ρ / p), mul_div_mul_left _ _ hw.ne']

theorem combinedShare_mem (hj : 0 < j) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    combinedShare j ρ p ∈ Icc (0 : ℝ) 1 :=
  mixingShare_mem (momentScale_pos hj hp.le) (momentScale_pos hj le_rfl) (div_nonneg hρ hp.le)

theorem combinedShare_two (hj : 0 < j) (ρ : ℝ) :
    combinedShare j ρ 2 = 3 * (j * ρ) / (4 + 3 * (j * ρ)) := by
  rw [combinedShare_eq hj, rewardRadius, Real.rpow_two, Real.sq_sqrt (by positivity),
    ← mul_div_mul_left _ _ (show 6 * j ≠ 0 by positivity)]
  congr 1 <;> field_simp <;> ring

end

theorem full_equivalent (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    let J := atomPrecision D (adjustedAtom D R S)
    let w := fun n => rewardRadius (J n)
    Tendsto (fun n => R n * (∫ ω, fullReport D Y R S p n ω ∂P) /
      (w n * (w n ^ p / (p + 1) + S n / p))) atTop (𝓝 1) := by
  intro J w
  have hh := full_leading hx hd ht h hs hp (hs.mono fun _ hi => adjusted_eq hi R D)
  refine hh.1.mean.congr' ?_
  filter_upwards [(h.window ht).basic] with n hn
  unfold fullWeight
  rw [fullEstimate, combinedScale_eq (zero_lt_one.trans hn.2.1), integral_const_mul]

theorem full_risk (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    let J := atomPrecision D (adjustedAtom D R S)
    Tendsto (fun n => R n * expectedRisk P D Y n (R n) (S n) /
      (√(2 / J n) * (2 / J n / 3 + S n / 2))) atTop (𝓝 1) := by
  intro J
  have hh := full_equivalent hx hd ht h hs zero_lt_two
  refine hh.congr' ?_
  filter_upwards [(h.window ht).basic] with n hn
  have hj : 0 < J n := zero_lt_one.trans hn.2.1
  simp only [fullReport, Atom.fullMoment_two, expectedRisk, rewardRadius, Real.rpow_two,
    Real.sq_sqrt (show 0 ≤ 2 / J n by positivity), show (2 : ℝ) + 1 = 3 by norm_num, J]

theorem full_retention (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    {ε : ℝ} (he : 0 < ε) :
    let V := adjustedAtom D R S
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      let z := combinedShare (atomPrecision D V n) (S n) p
      |weightedMean P u (fullReport D Y R S p n) -
        ((1 - z) * weightedMean P u (momentReport D Y V p n) +
          z * weightedMean P u (momentReport D Y V 0 n))| < ε := by
  intro V
  have hh := full_leading hx hd ht h hs hp (hs.mono fun _ hi => adjusted_eq hi R D)
  have ha : ∀ᶠ n in atTop, 0 ≤ S n / p := hs.mono fun _ hi => div_nonneg hi hp.le
  have hm := (direct_leading hx hd ht h hp.le).mix_transfer (direct_leading hx hd ht h le_rfl)
    ha hh.1 hh.2 he
  filter_upwards [hm, hs, h.positive] with n hn hs' hv u hu
  have hr : 0 < R n := (adjusted_eq hs' R D) ▸ mul_pos hv
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs' (allowance_pos _).le))
  have hscale (f : Ω → ℝ) {c : ℝ} (hc : c ≠ 0) :
      weightedMean P u (fun ω => c * f ω) = weightedMean P u f := by
    simp only [weightedMean, mul_left_comm (u _) c, integral_const_mul, mul_div_mul_left _ _ hc]
  have h₃ := hn u hu
  unfold fullWeight directWeight at h₃
  simpa only [hscale _ hr.ne', hscale _ hv.ne', directEstimate, combinedShare, V] using h₃

end Rati.SLT.DiscountProbe.Local
