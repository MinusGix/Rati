/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagScale
import Rati.Condensation.ParityPinningPrices

/-!
# Entropy estimates within the flag interval

All conditional flag probabilities are small perturbations of the same
scale. Their entropies per unit flag mass, as well as their derivatives,
can therefore be compared to one common value.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority

variable {n : Noise} {x y z b : ℝ}

theorem log_dist {a δ : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y)
    (hd : |x - y| ≤ δ * a) : |log x - log y| ≤ δ := by
  have px := ha.trans_le hx
  have py := ha.trans_le hy
  have hδ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) ha
  have up {u v : ℝ} (hu : 0 < u) (hv : a ≤ v) (h : u-v ≤ δ*a) :
      log u - log v ≤ δ := by
    have v0 := ha.trans_le hv
    rw [← log_div hu.ne' v0.ne']
    refine (log_le_sub_one_of_pos (div_pos hu v0)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ v0]
    linarith only [h,mul_le_mul_of_nonneg_left hv hδ]
  rw [abs_le] at hd ⊢
  exact ⟨by linarith only [up py hx (by linarith only [hd.1])], up px hy hd.2⟩

theorem log_near_one {δ : ℝ} (hx : 1 / 2 ≤ x) (hd : |x - 1| ≤ δ) : |log x| ≤ 2*δ := by
  simpa only [log_one,sub_zero] using
    log_dist (by norm_num : (0:ℝ) < 1/2) hx (by norm_num : (1:ℝ)/2 ≤ 1)
      (δ := 2*δ) (by linarith)

namespace Close
variable (hx : Close n x) (h : VeryHigh n)
include hx h

theorem scaled (hb : b ∈ Icc (1 - corr n) (1 + corr n)) :
    b*x ∈ Icc (scale n / 2) (4 * scale n) ∧ |log (b*x) + depth n| ≤ 6 * corr n := by
  have up := hx.upper
  have r := (scale_mem n).1
  have l := mul_le_mul_of_nonneg_right hb.1 hx.pos.le
  have u := mul_le_mul_of_nonneg_right hb.2 hx.pos.le
  have bnd := mul_le_mul_of_nonneg_left up (corr_pos n).le
  have e : |b*x - scale n| ≤ 3*corr n*scale n := by
    obtain ⟨e₁,e₂⟩ := abs_le.mp hx
    rw [abs_le]
    constructor <;> linarith only [l,u,bnd,e₁,e₂,mul_pos (corr_pos n) r]
  have w := mul_le_mul_of_nonneg_right h.weak r.le
  have lo : scale n / 2 ≤ b*x := by linarith only [(abs_le.mp e).1,w,r]
  refine ⟨⟨lo,by linarith only [(abs_le.mp e).2,w,r]⟩,?_⟩
  rw [depth,← sub_eq_add_neg]
  exact log_dist (half_pos r) lo (by linarith) (by linarith only [e])

theorem slope (hb : b ∈ Icc (1 - corr n) (1 + corr n)) :
    |binSlope (b*x) - depth n| ≤ 8 * corr n := by
  obtain ⟨⟨hl,hu⟩,e⟩ := hx.scaled h hb
  have f : |log (1-b*x)| ≤ 2*corr n := by
    apply log_near_one (by linarith only [hu,h.small])
    rw [abs_le]
    constructor <;> linarith only [hl,hu,h.scale_corr,(scale_mem n).1,corr_pos n]
  rw [binSlope,abs_le]
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp f).1,(abs_le.mp f).2]

theorem log_range : |log x + depth n| ≤ corr n / 3 := by
  have r := (scale_mem n).1
  have lo : 3/4*scale n ≤ x := by
    linarith only [hx.range.1,r,mul_le_mul_of_nonneg_right h.weak r.le]
  rw [depth,← sub_eq_add_neg]
  exact log_dist (by positivity : 0 < 3/4*scale n) lo (by linarith)
    (by unfold Close at hx; linarith only [hx])

end Close

theorem two_p (n : Noise) : 2 * n.p = 1 - corr n := by unfold corr; ring

theorem two_d (n : Noise) : 2 * (1-n.p) = 1 + corr n := by unfold corr; ring

/-- Entropy charge per unit of collision mass at the more likely bit. -/
def unitCost (n : Noise) (x : ℝ) := binEntropy ((1-n.p)*(2*x)) / x

/-- The same first-order charge for both readers, including all dependence
on the correlation in the leading logarithmic term. -/
def center (n : Noise) := (1+corr n) * (1+depth n-log (1+corr n))

theorem center_mem (h : VeryHigh n) : center n ∈ Icc (depth n) (5/4 * depth n) := by
  have k := corr_pos n
  have a := log_nonneg (show 1 ≤ 1+corr n by linarith)
  have b := log_le_sub_one_of_pos (show 0 < 1+corr n by linarith)
  unfold center
  exact ⟨le_trans (by linarith only [h.weak,b])
      (le_mul_of_one_le_left (by linarith only [h.deep,h.weak,b]) (by linarith)),
    by linarith only [mul_le_mul_of_nonneg_right h.weak (depth_pos n).le,h.deep,h.weak,
      a,mul_nonneg k.le a]⟩

namespace Close
variable (hx : Close n x) (h : VeryHigh n)
include hx h

theorem unit_bound : |unitCost n x - center n| ≤ 1 / 64 := by
  have a := hx.scaled h (right_mem_Icc.mpr (by linarith [corr_pos n] :
    1 - corr n ≤ 1 + corr n))
  have k := corr_pos n
  have p := hx.pos
  have xp := add_pos zero_lt_one k
  have t := mul_pos xp p
  obtain ⟨l,u⟩ := entropy_bounds ⟨t.le,by linarith only [a.1.2,h.small]⟩
  rw [envelope_eq,log_mul xp.ne' p.ne'] at l u
  have w := hx.log_range h
  have m : (1+corr n)*x ≤ 2*x := by
    linarith only [mul_le_mul_of_nonneg_right h.weak p.le,p]
  have sq : ((1+corr n)*x)^2 ≤ 8 * scale n * x := by
    linarith only [mul_le_mul a.1.2 m t.le (by linarith [(scale_mem n).1])]
  rw [unitCost,show (1-n.p)*(2*x) = (1+corr n)*x by unfold corr; ring,center,abs_le,
    le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ p,div_le_iff₀ p]
  have drift : |log x + depth n| ≤ 1/96 := w.trans (by linarith only [h.weak])
  have top := mul_le_mul_of_nonneg_left (abs_le.mp drift).2 t.le
  have bot := mul_le_mul_of_nonneg_left (abs_le.mp drift).1 t.le
  constructor <;> linarith only [l,u,top,bot,sq,p,
    mul_le_mul_of_nonneg_right h.small p.le,mul_le_mul_of_nonneg_right h.weak p.le]

theorem unit_upper : unitCost n x ≤ 3/2 * depth n := by
  linarith only [(abs_le.mp (hx.unit_bound h)).2,(center_mem h).2,h.deep]

theorem charge_upper : binEntropy ((1-n.p)*(2*x)) ≤ 3 * information n := by
  have u := (div_le_iff₀ hx.pos).mp (hx.unit_upper h)
  rw [info_depth]
  linarith only [u,(scale_mem n).1,mul_le_mul_of_nonneg_right hx.upper (depth_pos n).le]

theorem charge_abs : |binEntropy ((1-n.p)*(2*x))| ≤ 3 * corr n ^ 2 := by
  have p : 0 < 1-n.p := by linarith [n.small]
  have e := binEntropy_nonneg (mul_nonneg p.le (hx.mark h).1.le)
    ((mul_le_of_le_one_right p.le (hx.mark h).2.le).trans (by linarith [n.pos]))
  rw [abs_of_nonneg e]
  linarith only [hx.charge_upper h,info_upper n]

private theorem base_slope :
    |n.p * binSlope (n.p*(2*x)) + (1-n.p)*binSlope ((1-n.p)*(2*x)) - depth n| ≤
      corr n / 2 := by
  have k := corr_pos n
  have a := sub_pos.mpr (corr_lt n)
  have b := add_pos zero_lt_one k
  have l := hx.pos
  have e : n.p*(2*x) = (1-corr n)*x := by unfold corr; ring
  have f : (1-n.p)*(2*x) = (1+corr n)*x := by unfold corr; ring
  have bound {y : ℝ} (z : y ∈ Icc (0 : ℝ) (4 * scale n)) :
      |log (1-y)| ≤ 8*scale n := by
    have s := log_near_one (show 1/2 ≤ 1-y by linarith only [z.2,h.small])
      (show |1-y-1| ≤ 4*scale n by rw [abs_le]; constructor <;> linarith [z.1,z.2])
    linarith only [s]
  have p := bound (y := (1-corr n)*x)
    ⟨(mul_pos a l).le,by linarith only [hx.upper,l,mul_pos k l]⟩
  have d := bound (y := (1+corr n)*x)
    ⟨(mul_pos b l).le,by linarith only [hx.upper,mul_le_mul_of_nonneg_right (corr_lt n).le l.le]⟩
  have id : n.p*log (1-corr n) + (1-n.p)*log (1+corr n) = information n := by
    rw [info_eq]
    unfold corr
    ring
  have v : 0 ≤ 1-n.p := by linarith [n.small]
  rw [binSlope,binSlope,e,f,log_mul a.ne' l.ne',log_mul b.ne' l.ne',abs_le]
  constructor <;> linarith only [id,mul_le_mul_of_nonneg_left (abs_le.mp p).1 n.pos.le,
    mul_le_mul_of_nonneg_left (abs_le.mp p).2 n.pos.le,
    mul_le_mul_of_nonneg_left (abs_le.mp d).1 v,mul_le_mul_of_nonneg_left (abs_le.mp d).2 v,
    (abs_le.mp (hx.log_range h)).1,(abs_le.mp (hx.log_range h)).2,
    h.info,h.scale_corr,k,info_pos n]

theorem singleton_slope {q : ℝ} (l : 0 ≤ q) (u : q ≤ 4 * scale n) :
    |n.p * binSlope (n.p*(2*x)) + (1-q)*(1-n.p)*binSlope ((1-n.p)*(2*x)) - depth n| ≤
      corr n := by
  have b := hx.slope h (right_mem_Icc.mpr (by linarith [corr_pos n] :
    1 - corr n ≤ 1 + corr n))
  rw [← two_d,show 2*(1-n.p)*x = (1-n.p)*(2*x) by ring] at b
  have w : 0 ≤ q*(1-n.p) := mul_nonneg l (by linarith [n.small])
  have z : q*(1-n.p) ≤ 4*scale n := by linarith only [u,mul_nonneg l n.pos.le]
  have d : binSlope ((1-n.p)*(2*x)) ∈ Icc 0 (2*depth n) :=
    ⟨by linarith only [(abs_le.mp b).1,h.weak,h.deep],
      by linarith only [(abs_le.mp b).2,h.weak,h.deep]⟩
  have step : q*(1-n.p)*depth n ≤ 4*information n := by
    rw [info_depth]
    linarith only [(scale_mem n).1,mul_le_mul_of_nonneg_right z (depth_pos n).le]
  rw [abs_le]
  constructor <;> linarith only [step,h.info,corr_pos n,(abs_le.mp (hx.base_slope h)).1,
    (abs_le.mp (hx.base_slope h)).2,mul_nonneg w d.1,mul_le_mul_of_nonneg_left d.2 w]

end Close

end Rati.Condensation.NoisyParity.Masks.Weak
