/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagMarginals

/-!
# Mean cost and marginal cost of a report

An agreement pays the mean binary entropy per unit mass. Stationarity
sets the marginal cost. Subtracting the two removes the logarithm of the
flag width. In the difference of the two tolls, the common information
term cancels too.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
open Real Set Rati.Learning

open Priority
variable {n : Noise} {x y r s z d θ g K α β : ℝ}

/-- Entropy of silence per unit mass of the report. -/
def meanLoss (z : ℝ) := negMulLog (1-z) / z

/-- Correction from the singleton slope to the mean cost at density g. -/
def correction (n : Noise) (x g : ℝ) :=
  meanLoss (g*x) - log g + information n + adjustment n x

theorem meanLoss_bounds (hz : 0 < z) (lt : z < 1) :
    1-z/2-z^2/2 ≤ meanLoss z ∧ meanLoss z ≤ 1-z/2 := by
  have t := sub_pos.mpr lt
  have low := mul_le_mul_of_nonneg_left (rem_lower hz.le lt) t.le
  have high := (le_div_iff₀ (mul_pos two_pos t)).mp (rem_upper le_rfl hz.le lt)
  unfold rem at low high
  rw [meanLoss,negMulLog,le_div_iff₀ hz,div_le_iff₀ hz]
  constructor <;> linarith only [low,high]

theorem per_eq (hz : 0 < z) : per z = meanLoss z - log z := by
  rw [per,meanLoss,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
  field_simp
  ring

theorem unit_eq (r z : ℝ) : unit r z = meanLoss z + r*per z := by
  unfold unit payment per meanLoss
  ring

theorem quote_rate (n : Noise) (hg : 0 < g) (hx : 0 < x) :
    quote K r x g = meanLoss (g*x) + r * sideSlope n x +
      r * correction n x g - K - log g := by
  rw [quote,unit_eq,per_eq (mul_pos hg hx),log_mul hg.ne' hx.ne',correction,sideSlope_eq n hx]
  ring

theorem toll_rate (n : Noise) (hg : 0 < g) (hx : 0 < x) :
    toll r g x = g * (r * sideSlope n x + r * correction n x g) := by
  rw [toll,per_eq (mul_pos hg hx),log_mul hg.ne' hx.ne',correction,sideSlope_eq n hx]
  ring

def columnCost (n : Noise) (x y α : ℝ) :=
  information n + increment n y x + α * markCost n y

def rowCost (n : Noise) (y α : ℝ) :=
  information n + increment n (pinMass n) y + α * pinMass n * markSlope n y

variable (stat : Stationary n x y α β)
include stat in
theorem column_rate : β * sideSlope n x = columnCost n x y α := by
  rw [stat.left,columnCost,increment]
  ring

include stat in
theorem row_rate : α * sideSlope n y = rowCost n y α := by
  unfold rowCost increment
  linarith only [stat.right]

def difference (n : Noise) (x y α β : ℝ) :=
  let b := 1 + corr n
  increment n y x - increment n (pinMass n) y +
    α * (-log (1-b*y) + (y-pinMass n)*markSlope n y) +
    β * correction n x b - α * correction n y b

include stat in
theorem difference_eq (hx : 0 < x) (hy : 0 < y) :
    let b := 1 + corr n
    toll β b x - toll α b y = b * difference n x y α β := by
  have e : markCost n y = -log (1-(1+corr n)*y) + y*markSlope n y := by
    rw [markCost,markSlope,binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      negMulLog,negMulLog]
    ring
  have p := add_pos zero_lt_one (corr_pos n)
  dsimp only
  rw [toll_rate n p hx,toll_rate n p hy,column_rate stat,row_rate stat,columnCost,
    rowCost,difference,e]
  ring

theorem combined_eq (K x y α β g : ℝ) :
    combined K x y α β g = g * (meanLoss (g*x) + meanLoss (g*y) - K - log g) +
      toll α g y + toll β g x := by
  simp only [combined,quote,unit_eq,toll]
  ring

theorem combined_lower (hg : 0 < g) (hy : 0 < y) (hy' : g * y ≤ 1) (hr : 0 ≤ α) :
    g * (meanLoss (g*x) + meanLoss (g*y) - K - log g) ≤
      combined K x y α β g - toll β g x := by
  rw [combined_eq,add_sub_cancel_right]
  have p := mul_pos hg hy
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hr hg.le)
    (div_nonneg (binEntropy_nonneg p.le hy') p.le))

theorem secant_bound (hr : 0 ≤ r) (rs : r ≤ s) (ht : 1 / 2 ≤ θ) (hz : 0 ≤ z)
    (zd : z ≤ d) (dt : d < θ) (le : d ≤ 1 - θ) : secant r θ d ≤ secant s θ z := by
  have t : θ ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h := (payment_concave hr).slope_anti t
    (show z ∈ Icc (0:ℝ) 1 \ {θ} from ⟨⟨hz,by linarith⟩,(zd.trans_lt dt).ne⟩)
    (show d ∈ Icc (0:ℝ) 1 \ {θ} from ⟨⟨hz.trans zd,by linarith⟩,dt.ne⟩) zd
  rw [slope_comm _ θ d,slope_comm _ θ z,slope_def_field,slope_def_field] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (zd.trans dt.le))
  have l := binEntropy_strictMonoOn.monotoneOn ⟨hz,by linarith⟩
    (show 1-θ ∈ Icc (0:ℝ) 2⁻¹ from ⟨by linarith,by linarith⟩) (zd.trans le)
  rw [binEntropy_one_sub] at l
  unfold payment
  linarith only [mul_nonneg (sub_nonneg.mpr rs) (sub_nonneg.mpr l)]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
