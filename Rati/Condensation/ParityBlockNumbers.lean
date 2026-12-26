/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockPeak

/-!
# Certified long-word costs at the two maxima
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Rati.Condensation.Bracket Priority

private def priceBounds (q : ℚ) := Bracket.add (binary q)
  (Bracket.neg (Bracket.add (Bracket.scale (1-q) (binary (q / (2*(1-q)))))
    (Bracket.scale q (ln 2))))

private theorem rational {q : ℚ} (h : q ∈ Ioo (0 : ℚ) (1 / 2)) :
    Holds (priceBounds q) (binaryRate q) := by
  have b : 0 < 1-q := by linarith only [h.2]
  have d : q / (2*(1-q)) ∈ Ioo (0 : ℚ) 1 :=
    ⟨div_pos h.1 (by positivity),(div_lt_iff₀ (by positivity)).mpr (by linarith only [h.2])⟩
  have a := binary_spec (q := q) ⟨h.1,by linarith only [h.2]⟩
  simpa only [priceBounds,binaryRate,agreementFlip,sub_eq_add_neg,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_add,Rat.cast_neg]
    using a.add (((binary_spec d).scale b.le).add (Trial.two.scale h.1.le)).neg

/-- At the one-pair optimum's peak, long words cost less than 30%
of the optimized one-pair cost. -/
theorem rate_at_star :
    binaryRate star.p ∈ Ioo (0.06465465103977 : ℝ) 0.06465465103978 := by
  have a := rational (q := pLo) (by decide +kernel)
  have b := rational (q := pHi) (by decide +kernel)
  have low := (Rat.cast_lt (K := ℝ)).mpr (show
    0.06465465103977 < (priceBounds pHi).lo by decide +kernel)
  have high := (Rat.cast_lt (K := ℝ)).mpr (show
    (priceBounds pLo).hi < 0.06465465103978 by decide +kernel)
  have x : (pLo : ℝ) ∈ Ico peakNoise.p (1 / 2) :=
    ⟨peak_bounds.2.le.trans (by norm_num [pLo]),by norm_num [pLo]⟩
  have y : (pHi : ℝ) ∈ Ico peakNoise.p (1 / 2) :=
    ⟨peak_bounds.2.le.trans (by norm_num [pHi]),by norm_num [pHi]⟩
  have z : star.p ∈ Ico peakNoise.p (1 / 2) :=
    ⟨peak_before_star.le,star.noise.2.trans y.2⟩
  norm_num only [Rat.cast_ofScientific,Rat.cast_ofNat] at low high ⊢
  exact ⟨low.trans_le (b.1.trans (rate_falls.antitoneOn z y star.noise.2.le)),
    ((rate_falls.antitoneOn x z star.noise.1.le).trans a.2).trans_lt high⟩

theorem peak_price_bounds :
    binaryRate peakNoise.p ∈ Ioo (0.065265365236254006 : ℝ) 0.065265365236254007 := by
  let a : ℚ := 1.0674422488681229517
  let b : ℚ := 1.0674422488681229518
  have lo := ((Rat.cast_lt (K := ℝ)).mpr (show
    0.065265365236254006 < (ln a).lo by decide +kernel)).trans_le
      (ln_spec (q := a) (by decide +kernel)).1
  have hi := (ln_spec (q := b) (by decide +kernel)).2.trans_lt
    ((Rat.cast_lt (K := ℝ)).mpr (show (ln b).hi < 0.065265365236254007 by decide +kernel))
  have bound : tribonacci * (3-tribonacci) / 2 ∈ Icc (a : ℝ) b := by
    obtain ⟨h,k⟩ := root_mem
    norm_num [a,b]
    constructor <;> nlinarith only [h,k,sq_nonneg (tribonacci-1.83928675521416113255),
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr k.le)]
  rw [peak_value]
  norm_num only [Rat.cast_ofScientific,Rat.cast_ofNat] at lo hi bound ⊢
  exact ⟨lo.trans_le (log_le_log (by norm_num) bound.1),
    (log_le_log (by norm_num; linarith only [bound.1]) bound.2).trans_lt hi⟩

end Rati.Condensation.NoisyParity.Words
