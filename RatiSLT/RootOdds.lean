/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PriceComparison
import RatiSLT.ContrastCoefficients

/-! # The odds where the separation can be smallest

Use the square root of the first critical odds as a unit of price.
Its ratio to the contrast scale admits an additive approximation,
including sequences on which that ratio tends to zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter Set
open scoped Topology
open ProductModel Rati.Learning Atom

variable {D : Design} {R S V : ℕ → ℝ} {p q w ρ c : ℝ}
variable {k : ℝ}

def rootOdds (w p : ℝ) := Real.sqrt (criticalOdds w p)

theorem rootOdds_pos (hw : 0 < w) (hp : 0 < p) : 0 < rootOdds w p :=
  Real.sqrt_pos.mpr (criticalOdds_pos hw hp)

theorem rootOdds_eq (hw : 0 < w) (hp : 0 < p) :
    rootOdds w p = Real.sqrt (p / (p + 1)) * w ^ (p / 2) := by
  rw [rootOdds, criticalOdds, ← mul_div_assoc, mul_div_right_comm,
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (w ^ p), ← Real.rpow_mul hw.le,
    one_div, ← div_eq_mul_inv]

theorem rootMix_eq (hw : 0 < w) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    rootMix (entropyWeight w ρ p) = rootOdds w p * ρ / (criticalOdds w p + ρ ^ 2) := by
  have ha := criticalOdds_pos hw hp
  have hm := entropyWeight_mem hw hp ρ
  have hr := rootOdds_pos hw hp
  rw [rootMix, Real.sqrt_eq_iff_mul_self_eq (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))
    (by positivity), ← sq, div_pow, mul_pow, rootOdds, Real.sq_sqrt ha.le, entropyWeight,
    one_sub_div (by positivity), add_sub_cancel_right, div_mul_div_comm,
    sq (criticalOdds w p + ρ ^ 2), mul_comm (ρ ^ 2)]

theorem rootOdds_ratio (hw : w ∈ Ioc (0 : ℝ) 1) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    let m := entropyWeight w ρ p
    rootOdds w p / contrastScale w ρ p - rootMix m =
      (1 - m) * rootOdds w p +
        rootMix m * (criticalOdds w p * (-Real.log w)) + m * (rootOdds w p * (-Real.log w)) := by
  have ha := criticalOdds_pos hw.1 hp
  dsimp only
  rw [rootMix_eq hw.1 hρ hp, contrastScale, signalBoost, entropyWeight, div_div_eq_mul_div]
  field_simp
  ring

theorem rootOdds_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 < p) :
    Tendsto (fun n => rootOdds (cutoffWidth D V n) p) atTop (𝓝 0) := by
  simpa only [rootOdds, Real.sqrt_zero] using (criticalOdds_zero ht h hp).sqrt

theorem rootOdds_log_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    Tendsto (fun n => rootOdds (cutoffWidth D V n) p *
      (-Real.log (cutoffWidth D V n))) atTop (𝓝 0) := by
  have hh := (price_log_zero ht h hs (half_pos hp)).const_mul
    (Real.sqrt (p / (p + 1)) * ((p / 2 + 1) / (p / 2)))
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [cutoff_valid ht h hs] with n hi
  rw [rootOdds_eq hi.1.1 hp, criticalOdds]
  field_simp

theorem rootOdds_profile (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    Tendsto (fun n => rootOdds (cutoffWidth D V n) p /
      contrastScale (cutoffWidth D V n) (S n) p -
        rootMix (entropyWeight (cutoffWidth D V n) (S n) p))
      atTop (𝓝 0) := by
  have hm := entropyWeight_valid ht h hs hp
  have hz := hm.mono fun _ hi => rootMix_mem hi
  have h₁ := bdd_le_mul_tendsto_zero (hm.mono fun _ hi => sub_nonneg.mpr hi.2)
    (hm.mono fun _ hi => sub_le_self 1 hi.1) (rootOdds_zero ht h hp)
  have h₂ := bdd_le_mul_tendsto_zero (hz.mono fun _ hi => hi.1)
    (hz.mono fun _ hi => hi.2) (price_log_zero ht h hs hp)
  have h₃ := bdd_le_mul_tendsto_zero (hm.mono fun _ hi => hi.1)
    (hm.mono fun _ hi => hi.2) (rootOdds_log_zero ht h hs hp)
  have hh := (h₁.add h₂).add h₃
  rw [zero_add, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [cutoff_valid ht h hs, hs] with n hn hi
  exact (rootOdds_ratio hn.1 hi hp).symm

theorem rootOdds_limit_iff (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hp : 0 < p) (hk : 0 ≤ k) :
    Tendsto (fun n => entropyWeight (cutoffWidth D V n) (S n) p) atTop (𝓝 (priceWeight k)) ↔
      Tendsto (fun n => S n / rootOdds (cutoffWidth D V n) p) atTop (𝓝 k) := by
  rw [priceWeight, entropyWeight_limit_iff ht h hp (sq_nonneg k)]
  constructor
  · intro hh
    have hl := hh.sqrt
    rw [Real.sqrt_sq hk] at hl
    refine hl.congr' ?_
    filter_upwards [hs] with n hi
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hi]
    rfl
  intro hh
  refine (hh.pow 2).congr' ?_
  filter_upwards [cutoff_valid ht h hs] with n hn
  rw [div_pow, rootOdds, Real.sq_sqrt (criticalOdds_pos hn.1.1 hp).le]

end Rati.SLT.DiscountProbe.Local
