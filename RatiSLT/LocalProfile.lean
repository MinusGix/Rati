/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalFactor
import RatiSLT.ProductProfile

/-! # One record-level approximation for all three-model prior odds -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {α : Type*} {L : Filter α} {n : α → ℕ} {a : (i : α) → Fin (n i) → Bool} {z : ℝ}

def profile (t z r ρ : ℝ) :=
  ((1 + z ^ 2) / t + ρ / 2) /
    (1 + r * (2 * Real.sqrt t / mass z) + ρ * (Real.log t / 2))

theorem profile_pos {t r ρ : ℝ} (ht : 1 < t) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    0 < profile t z r ρ := by
  have := mass_pos z
  have := Real.log_pos ht
  have := zero_lt_one.trans ht
  unfold profile
  positivity

theorem null_eq {ι : Type*} [Fintype ι] (d : ι → ℝ) (a : ι → Bool) :
    ProductModel.nullFactor (likelihood d a) = 2 * root d / evidence d (tilt d a) := by
  have hd := ProductModel.direct_pos (continuous_likelihood d a) (likelihood_pos d a)
  have hp := likelihood_pos d a 0
  have := root_pos d
  rw [ProductModel.nullFactor, evidence, moment_eq]
  change _ = 2 * root d / (2 * root d / likelihood d a 0 * ProductModel.direct (likelihood d a) 1)
  field_simp

theorem null_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z)) :
    Tendsto (fun i => ProductModel.nullFactor (likelihood (D (n i)) (a i)) /
      (2 * root (D (n i)) / mass (tilt (D (n i)) (a i)))) L (𝓝 1) := by
  have he := ((continuous_mass.tendsto z).comp hz).div (evidence_tendsto hd ht hz)
    (mass_pos _).ne'
  rw [div_self (mass_pos _).ne'] at he
  refine he.congr fun i => ?_
  rw [Pi.div_apply, Function.comp_apply, null_eq, div_div_div_comm, div_self
    (mul_pos zero_lt_two (root_pos _)).ne', one_div, inv_div]

theorem profile_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z))
    {R S : α → ℝ} (hr : ∀ᶠ i in L, 0 ≤ R i) (hs : ∀ᶠ i in L, 0 ≤ S i) :
    Tendsto (fun i => ProductModel.withNull (R i) (S i) (likelihood (D (n i)) (a i)) /
      profile (time (D (n i))) (tilt (D (n i)) (a i)) (R i) (S i)) L (𝓝 1) := by
  refine ProductModel.withNull_profile (A := fun i =>
    (1 + tilt (D (n i)) (a i) ^ 2) / time (D (n i)))
    (C := fun i => Real.log (time (D (n i))) / 2)
    (fun i => continuous_likelihood _ _) (fun i => likelihood_pos _ _)
    hr hs ?_ ?_ ?_ (direct_zero hd ht hz) ?_ (null_tendsto hd ht hz) ?_
  · exact Eventually.of_forall fun i => div_pos (by positivity) (time_pos _)
  · exact Eventually.of_forall fun i => div_pos (mul_pos zero_lt_two (root_pos _)) (mass_pos _)
  · exact ((time_top ht).eventually (eventually_gt_atTop 1)).mono fun _ h =>
      half_pos (Real.log_pos h)
  · have hp : 0 < 1 + z ^ 2 := by positivity
    have he := (square_tendsto hd ht hz).div ((hz.pow 2).const_add 1) hp.ne'
    rw [div_self hp.ne'] at he
    refine he.congr fun i => ?_
    rw [Pi.div_apply, div_div_eq_mul_div, mul_comm]
  refine (factor_tendsto hd ht hz).congr fun i => ?_
  rw [div_div_eq_mul_div, mul_comm]

private theorem simultaneous {p : α → ℝ → ℝ → Prop}
    (h : ∀ R S : α → ℝ, (∀ i, 0 ≤ R i) → (∀ i, 0 ≤ S i) →
      ∀ᶠ i in L, p i (R i) (S i)) :
    ∀ᶠ i in L, ∀ r ≥ (0 : ℝ), ∀ ρ ≥ (0 : ℝ), p i r ρ := by
  have he (i) : ∃ r ρ, 0 ≤ r ∧ 0 ≤ ρ ∧ (p i r ρ → ∀ x ≥ 0, ∀ y ≥ 0, p i x y) := by
    by_cases hi : ∀ x ≥ 0, ∀ y ≥ 0, p i x y
    · exact ⟨0, 0, le_rfl, le_rfl, fun _ => hi⟩
    push Not at hi
    obtain ⟨x, hx, y, hy, hp⟩ := hi
    exact ⟨x, y, hx, hy, fun hxy => (hp hxy).elim⟩
  choose R S hr hs hp using he
  exact (h R S hr hs).mono hp

/-- One good set of records gives any fixed relative precision
simultaneously for all null and latent weights. -/
theorem uniform_profile (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in highProbability P atTop, ∀ r ≥ (0 : ℝ), ∀ ρ ≥ (0 : ℝ),
      |ProductModel.withNull r ρ (likelihood (D i.1) (fun j => Y i.1 j i.2)) /
        profile (time (D i.1)) (statistic D Y i.1 i.2) r ρ - 1| < ε := by
  refine (tight hx).eventually fun z => simultaneous fun R S hr hs => ?_
  have he := profile_tendsto hd (n := Prod.fst) (a := fun i j => Y i.1 j i.2)
    (ht.comp (atStatistic.fst P atTop (statistic D Y) z))
    (atStatistic.stat P _ (statistic D Y) z) (Eventually.of_forall hr) (Eventually.of_forall hs)
  simpa only [Real.dist_eq, statistic] using Metric.tendsto_nhds.mp he ε hε

/-- In particular both odds can depend on the very same record. -/
theorem empirical_profile (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {R S : ℕ → Ω → ℝ}
    (hr : ∀ᶠ i in highProbability P atTop, 0 ≤ R i.1 i.2)
    (hs : ∀ᶠ i in highProbability P atTop, 0 ≤ S i.1 i.2) :
    TendstoInMeasure P (fun n ω =>
      ProductModel.withNull (R n ω) (S n ω) (likelihood (D n) (fun j => Y n j ω)) /
        profile (time (D n)) (statistic D Y n ω) (R n ω) (S n ω)) atTop (fun _ => 1) := by
  refine highProbability.constant.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  filter_upwards [hr, hs, uniform_profile hx hd ht hε] with i hi hj hk
  rw [Real.dist_eq]
  exact hk _ hi _ hj

end Rati.SLT.DiscountProbe.Local
