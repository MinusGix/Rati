/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryQuiet
import Rati.Condensation.ParityFlagRates
import Rati.Condensation.ParityFlagFastLog

/-!
# A common lower bound for the two quiet-line prices

A secant from the largest possible conditional mark probability to
one half gives a price valid for every smaller probability. Against
the tangent price for silence, the two secants have a cancellation
that is uniform in the width.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Tangent
open Priority

variable {n : Noise} {x y z a b : ℝ}

variable {K r s g : ℝ} {f : Bool}

def secant (r z : ℝ) := (payment r (1/2) - payment r z) / (1/2-z)

private theorem secant_eq (r : ℝ) (hz : z < 1 / 2) :
    residual r (secant r z) z = residual r (secant r z) (1 / 2) := by
  unfold FlagBound.residual secant
  linarith only [div_mul_cancel₀ (payment r (1/2) - payment r z) (sub_pos.mpr hz).ne']

theorem residual_le (hr : 0 ≤ r) (hz : z < 1 / 2) (hy : y ∈ Icc 0 z) :
    residual r (secant r z) y ≤ residual r (secant r z) (1 / 2) := by
  obtain ⟨u,v,m,d⟩ := mix_exists (show z ∈ Icc y (1/2) from ⟨hy.2,hz.le⟩)
  have q : 0 < u := by
    rcases m.fst.eq_or_lt with eq|h
    · have e : v = 1 := by linarith only [eq,m.sum]
      rw [← eq,e] at d
      linarith only [d,hz]
    exact h
  have h := (residual_concave hr (secant r z)).2
    (show y ∈ Icc (0:ℝ) 1 from ⟨hy.1,by linarith [hy.2]⟩)
    (show (1:ℝ)/2 ∈ Icc 0 1 by norm_num) m.fst m.snd m.sum
  simp only [smul_eq_mul,← d,secant_eq r hz] at h
  apply le_of_mul_le_mul_left _ q
  linarith only [h,m.same (residual r (secant r z) (1/2))]

theorem half_payment (r : ℝ) : payment r (1 / 2) = (1 / 2 + r) * log 2 := by
  rw [payment,show (1:ℝ)-1/2 = 2⁻¹ by norm_num,one_div,binEntropy_two_inv,negMulLog,log_inv]
  ring

/-- The only transcendental test required for the sum of two base prices. -/
def Enough (b z r : ℝ) := (1 + log b) / 2 ≤ log 2 + r * (log 2 - binEntropy z)

theorem density_log (hb : b ∈ Icc (1.4 : ℝ) 1.68) : 0.336 ≤ log b := by
  have k : (0.336:ℝ) ≤ log 1.4 := by
    have t := (Fast.logs_spec (by decide +kernel : (0:ℚ) < 1.4)).1
    have l := (Rat.cast_le (K := ℝ) |>.mpr
      (show (0.336:ℚ) ≤ (Fast.logs 1.4).lo by decide +kernel)).trans t
    norm_num at l ⊢
    exact l
  exact k.trans (log_le_log (by norm_num) hb.1)

private theorem cancel (hx : x ∈ Ioc (0 : ℝ) 0.08) (hb : b ∈ Icc (1.4 : ℝ) 1.68)
    (f : Bool) :
    let u := x * scale f b
    (1 - 2*x + log b) * (1/2-u) + 2 * (1-u/2)*u ≤ (1 + log b) / 2 := by
  have t := mul_le_mul_of_nonneg_left hx.2 hx.1.le
  have d := density_log hb
  cases f
  · simp only [scale,Bool.false_eq_true,↓reduceIte]
    have k : 0.07 ≤ b*log b - b + 1 := by
      have e := sub_le_mul_log_div (show 0 ≤ b by linarith [hb.1])
        (by norm_num : (0:ℝ) ≤ 1.4) (by norm_num)
      rw [log_div (by linarith [hb.1]) (by norm_num)] at e
      have g := mul_le_mul_of_nonneg_left (density_log (b := 1.4) (by norm_num))
        (show 0 ≤ b by linarith [hb.1])
      linarith only [e,g,hb.1]
    have j : b*(2-b) ≤ 0.84 := by nlinarith only [hb.1]
    linarith only [t,hx.1,mul_le_mul_of_nonneg_left k hx.1.le,
      mul_le_mul_of_nonneg_left j (sq_nonneg x)]
  simp only [scale,↓reduceIte,mul_one]
  linarith only [t,hx.1,mul_le_mul_of_nonneg_left d hx.1.le]

theorem sum_secants (hx : x ∈ Ioc (0 : ℝ) 0.08) (hb : b ∈ Icc (1.4 : ℝ) 1.68)
    (hz : z = x * scale f b) (small : z ∈ Ioo (0 : ℝ) (1 / 2)) (cap : K ≤ 1 - 2 * x)
    (test : Enough b z (r + s)) : K + log b ≤ secant r z + secant s z := by
  have c := cancel hx hb f
  dsimp only at c
  rw [← hz] at c
  have m := (div_le_iff₀ small.1).mp
    (Contact.meanLoss_bounds small.1 (by linarith only [small.2])).2
  unfold Enough at test
  unfold secant
  rw [← add_div,le_div_iff₀ (sub_pos.mpr small.2),half_payment,half_payment,payment,payment]
  linarith only [c,m,test,mul_le_mul_of_nonneg_right cap (sub_pos.mpr small.2).le]

end Tangent

end Rati.Condensation.NoisyParity.Masks.Binary
