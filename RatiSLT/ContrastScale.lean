/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalPrice

/-! # The scale of the residual reward contrast

The odds enter twice. Near the second transition the square of
the latent odds is comparable to the critical odds of the first.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter Set
open scoped Topology
open ProductModel Rati.Learning Atom

variable {D : Design} {R S V : ℕ → ℝ} {p q w ρ c : ℝ}

def contrastScale (w ρ p : ℝ) :=
  (criticalOdds w p + ρ ^ 2) / ((criticalOdds w p + ρ) * signalBoost w ρ)

def entropyWeight (w ρ p : ℝ) := ρ ^ 2 / (criticalOdds w p + ρ ^ 2)

def overlap (w ρ p : ℝ) := criticalOdds w p * ρ / (criticalOdds w p + ρ ^ 2)

theorem contrastScale_pos (hw : w ∈ Ioc (0 : ℝ) 1) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    0 < contrastScale w ρ p := by
  have ha := criticalOdds_pos hw.1 hp
  have hl := neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)
  unfold contrastScale signalBoost
  positivity

theorem entropyWeight_mem (hw : 0 < w) (hp : 0 < p) (ρ : ℝ) :
    entropyWeight w ρ p ∈ Icc (0 : ℝ) 1 := by
  have ha := criticalOdds_pos hw hp
  exact ⟨div_nonneg (sq_nonneg _) (by positivity : 0 < criticalOdds w p + ρ ^ 2).le,
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left ha.le)⟩

theorem entropyWeight_eq {j : ℝ} (hj : 0 < j) (hp : 0 < p) (ρ : ℝ) :
    entropyWeight (rewardRadius j) ρ p = combinedShare j (ρ ^ 2) p := by
  rw [combinedShare_eq hj, entropyWeight, criticalOdds]
  symm
  rw [← mul_div_mul_left _ _ hp.ne',
    mul_div_cancel₀ _ hp.ne', mul_add, mul_div_cancel₀ _ hp.ne']

theorem overlap_bound (hw : 0 < w) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    overlap w ρ p ≤ w ^ (p / 2) := by
  have ha := criticalOdds_pos hw hp
  have hb := Real.rpow_pos_of_pos hw (p / 2)
  have hc : criticalOdds w p ≤ (w ^ (p / 2)) ^ 2 := by
    rw [criticalOdds, ← Real.rpow_mul_natCast hw.le]
    push_cast
    rw [div_mul_cancel₀ _ two_ne_zero, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [Real.rpow_pos_of_pos hw p]
  rw [overlap, div_le_iff₀ (by positivity)]
  rcases le_total ρ (w ^ (p / 2)) with hh | hh
  · exact (mul_le_mul_of_nonneg_left hh ha.le).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hb.le)
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hb.le) hρ
  linarith only [hv, mul_le_mul_of_nonneg_right hc hρ, mul_nonneg hb.le ha.le]

theorem entropyWeight_limit_iff (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 < p) (hc : 0 ≤ c) :
    Tendsto (fun n => entropyWeight (cutoffWidth D V n) (S n) p) atTop (𝓝 (c / (1 + c))) ↔
    Tendsto (fun n => S n ^ 2 / criticalOdds (cutoffWidth D V n) p) atTop (𝓝 c) := by
  have he : (fun n => entropyWeight (cutoffWidth D V n) (S n) p) =ᶠ[atTop]
      fun n => combinedShare (atomPrecision D V n) (S n ^ 2) p :=
    (h.window ht).basic.mono fun _ hn => entropyWeight_eq (zero_lt_one.trans hn.2.1) hp _
  rw [tendsto_congr' he]
  exact combinedShare_limit_iff ht h (S := fun n => S n ^ 2)
    (Eventually.of_forall fun _ => sq_nonneg _) hp hc

theorem entropyWeight_one_iff (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 < p) :
    Tendsto (fun n => entropyWeight (cutoffWidth D V n) (S n) p) atTop (𝓝 1) ↔
    Tendsto (fun n => S n ^ 2 / criticalOdds (cutoffWidth D V n) p) atTop atTop := by
  have he : (fun n => entropyWeight (cutoffWidth D V n) (S n) p) =ᶠ[atTop]
      fun n => combinedShare (atomPrecision D V n) (S n ^ 2) p :=
    (h.window ht).basic.mono fun _ hn => entropyWeight_eq (zero_lt_one.trans hn.2.1) hp _
  rw [tendsto_congr' he]
  exact combinedShare_one_iff ht h (S := fun n => S n ^ 2)
    (Eventually.of_forall fun _ => sq_nonneg _) hp

theorem overlap_log_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    Tendsto (fun n => overlap (cutoffWidth D V n) (S n) p *
      (-Real.log (cutoffWidth D V n))) atTop (𝓝 0) := by
  have hu : Tendsto (cutoffWidth D V) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨cutoffWidth_zero ht h, (cutoff_valid ht h hs).mono
      fun _ hn => hn.1.1⟩
  have hh := (isLittleO_log_rpow_atTop (half_pos hp)).tendsto_div_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero.comp hu)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [cutoff_valid ht h hs, hs] with n hn hi
    have hl := neg_nonneg.mpr (Real.log_nonpos hn.1.1.le hn.1.2)
    have ha := criticalOdds_pos hn.1.1 hp
    unfold overlap
    positivity
  filter_upwards [cutoff_valid ht h hs, hs] with n hn hi
  simp only [Function.comp_apply, Real.log_inv, Real.inv_rpow hn.1.1.le, div_inv_eq_mul]
  rw [mul_comm (-Real.log _)]
  exact mul_le_mul_of_nonneg_right (overlap_bound hn.1.1 hi hp)
    (neg_nonneg.mpr (Real.log_nonpos hn.1.1.le hn.1.2))

theorem overlap_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    Tendsto (fun n => overlap (cutoffWidth D V n) (S n) p) atTop (𝓝 0) := by
  have hh := (cutoffWidth_zero ht h).rpow_const (Or.inr (half_pos hp).le)
  rw [Real.zero_rpow (half_pos hp).ne'] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [cutoff_valid ht h hs, hs] with n hn hi
    have ha := criticalOdds_pos hn.1.1 hp
    unfold overlap
    positivity
  filter_upwards [cutoff_valid ht h hs, hs] with n hn hi
  exact overlap_bound hn.1.1 hi hp

theorem nonnull_ratio (hw : w ∈ Ioc (0 : ℝ) 1) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    (ρ / signalBoost w ρ) / contrastScale w ρ p =
      entropyWeight w ρ p + overlap w ρ p := by
  have ha := criticalOdds_pos hw.1 hp
  have hl := neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)
  have hB : 0 < signalBoost w ρ := by unfold signalBoost; positivity
  unfold contrastScale entropyWeight overlap
  field_simp
  ring

theorem reward_ratio (hw : w ∈ Ioc (0 : ℝ) 1) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    ((p - ρ) * w ^ p / (p * w ^ p + (p + 1) * ρ)) / contrastScale w ρ p =
      1 - entropyWeight w ρ p + overlap w ρ p * (-Real.log w) - overlap w ρ p / p -
        entropyWeight w ρ p * (criticalOdds w p * (-Real.log w)) / p := by
  have ha := criticalOdds_pos hw.1 hp
  have hl := neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)
  have he : (p - ρ) * w ^ p / (p * w ^ p + (p + 1) * ρ) =
      (1 - ρ / p) * criticalOdds w p / (criticalOdds w p + ρ) := by
    have hw' := hw.1
    have ha' : 0 < p * (w ^ p / (p + 1)) := ha
    unfold criticalOdds
    field_simp
  rw [he]
  unfold contrastScale entropyWeight overlap signalBoost
  field_simp
  ring

theorem criticalOdds_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 < p) :
    Tendsto (fun n => criticalOdds (cutoffWidth D V n) p) atTop (𝓝 0) := by
  have hh := (((cutoffWidth_zero ht h).rpow_const (Or.inr hp.le)).div_const
    (p + 1)).const_mul p
  rwa [Real.zero_rpow hp.ne', zero_div, mul_zero] at hh

end Rati.SLT.DiscountProbe.Local
