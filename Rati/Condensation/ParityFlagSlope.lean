/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagLog

/-!
# Joint slopes at small marks

The apparent logarithmic singularity at zero cancels out of the
derivative of the joint cost. Two remaining logarithms compare products
of conditional miss probabilities to the actual probability of silence.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {q r : ℝ}

private def silence (n : Noise) (q r : ℝ) := 1 - q/2 - second n.p q r

private def offset (n : Noise) (q r f : ℝ) :=
  log ((1-(1-n.p)*q)*(1-f*r)) - log (silence n q r)

private theorem slope_identity (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    slopeR n 0 q r + information n =
      q*(1-n.p)*log (1+corr n) + n.p * offset n q r n.p +
        (1-q)*(1-n.p) * offset n q r (1-n.p) := by
  have d : 0 < 1-n.p := by linarith [n.small]
  have e : 0 < 1-(1-n.p)*q :=
    sub_pos.mpr ((mul_lt_of_lt_one_right d hq.2).trans (by linarith [n.pos]))
  have a := sub_pos.mpr ((mul_lt_of_lt_one_right n.pos hr.2).trans
    (by linarith [n.small] : n.p < 1))
  have b := sub_pos.mpr ((mul_lt_of_lt_one_right d hr.2).trans
    (by linarith [n.pos] : 1-n.p < 1))
  have k := add_pos zero_lt_one (corr_pos n)
  have m := sub_pos.mpr (corr_lt n)
  have v := half_pos hr.1
  rw [slopeR,info_eq,offset,offset,binSlope,binSlope,
    log_mul e.ne' a.ne',log_mul e.ne' b.ne',silence,
    show second n.p q r = (1-(1-n.p)*q)*(r/2) by unfold second; ring,log_mul e.ne' v.ne',
    show n.p*r = (1-corr n)*(r/2) by unfold corr; ring,
    show (1-n.p)*r = (1+corr n)*(r/2) by unfold corr; ring,log_mul k.ne' v.ne',log_mul m.ne' v.ne']
  unfold corr
  ring

private theorem offset_bound (h : VeryHigh n) (hq : q ∈ Icc (0 : ℝ) (4 * scale n))
    (hr : r ∈ Icc (0 : ℝ) (4 * scale n)) (f : ℝ)
    (hf : f = n.p ∨ f = 1 - n.p) : |offset n q r f| ≤ 8 * corr n * scale n := by
  have d : 0 < 1-n.p := by linarith [n.small]
  have l : 0 ≤ f := by rcases hf with rfl|rfl <;> linarith [n.pos]
  have u : f ≤ 1 := by rcases hf with rfl|rfl <;> linarith [n.pos,n.small]
  have x : 0 ≤ (1-n.p)*q := mul_nonneg d.le hq.1
  have b : (1-n.p)*q ≤ 4*scale n := by linarith only [hq.2,mul_nonneg n.pos.le hq.1]
  have c := (mul_le_of_le_one_left hr.1 u).trans hr.2
  unfold offset
  apply log_dist (a := 1/2) (by norm_num)
  · linarith only [h.small,b,c,mul_nonneg x (mul_nonneg l hr.1)]
  · unfold silence second
    linarith only [h.small,hq.2,hr.2,mul_nonneg x hr.1]
  have k := (corr_pos n).le
  have z := mul_nonneg k (mul_nonneg x hr.1)
  have t := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hr.1 (b.trans (by linarith [h.small]))) k
  have qu := mul_le_mul_of_nonneg_left hq.2 k
  have ru := mul_le_mul_of_nonneg_left hr.2 k
  have ql := mul_nonneg k hq.1
  have rl := mul_nonneg k hr.1
  rw [abs_le]
  unfold silence second
  unfold corr at *
  rcases hf with rfl | rfl <;> constructor <;> linarith only [z,t,qu,ru,ql,rl]

private def shift (n : Noise) (q r f : ℝ) :=
  (1-(1-n.p)*q)*(1-f*r) - silence n q r

/-- The log ratio differs from the difference of its arguments by a
second-order term. Multiplying the logarithm by either argument brackets
that difference. -/
private theorem offset_shift (h : VeryHigh n) (hq : q ∈ Icc (0 : ℝ) (4 * scale n))
    (hr : r ∈ Icc (0 : ℝ) (4 * scale n)) (f : ℝ)
    (hf : f = n.p ∨ f = 1 - n.p) :
    |offset n q r f - shift n q r f| ≤ corr n ^ 2 * scale n := by
  let u := (1-(1-n.p)*q)*(1-f*r)
  let v := silence n q r
  have a : 0 ≤ (1-n.p)*q := mul_nonneg (by linarith [n.small]) hq.1
  have b : (1-n.p)*q ≤ 4*scale n := by linarith only [hq.2,mul_nonneg n.pos.le hq.1]
  have c : 0 ≤ f*r := mul_nonneg (by rcases hf with rfl|rfl <;> linarith [n.pos,n.small]) hr.1
  have d : f*r ≤ 4*scale n :=
    (mul_le_of_le_one_left hr.1 (by rcases hf with rfl|rfl <;> linarith [n.pos,n.small])).trans hr.2
  have lo := mul_le_of_le_one_left hr.1 (b.trans (by linarith [h.small] : 4*scale n ≤ 1))
  have x : 1-u ∈ Icc (0:ℝ) (8*scale n) := by
    unfold u
    constructor <;> linarith only [a,b,c,d,mul_nonneg a c,
      mul_le_of_le_one_left c (b.trans (by linarith [h.small] : 4*scale n ≤ 1))]
  have y : 1-v ∈ Icc (0:ℝ) (8*scale n) := by
    unfold v silence second
    constructor <;> linarith only [hq.1,hq.2,hr.1,hr.2,lo,mul_nonneg a hr.1,(scale_mem n).1]
  have pu : 0 < u := by linarith only [x.2,h.small]
  have pv : 0 < v := by linarith only [y.2,h.small]
  let z := log u - log v
  have m : z ≤ 8*corr n*scale n := (abs_le.mp (offset_bound h hq hr f hf)).2
  have o : -(8*corr n*scale n) ≤ z := (abs_le.mp (offset_bound h hq hr f hf)).1
  have k := Rati.Learning.sub_le_mul_log_div pu.le pv.le (fun _ => pv.ne')
  have l := Rati.Learning.sub_le_mul_log_div pv.le pu.le (fun _ => pu.ne')
  rw [log_div pu.ne' pv.ne'] at k
  rw [log_div pv.ne' pu.ne'] at l
  have g := mul_pos (corr_pos n) (scale_mem n).1
  have cap := mul_le_mul_of_nonneg_right h.scale_corr g.le
  change |z - (u-v)| ≤ _
  rw [abs_le]
  have ml := mul_le_mul_of_nonneg_right o x.1
  have mu := mul_le_mul_of_nonneg_right m y.1
  unfold z at *
  constructor <;> linarith only [ml,mu,k,l,cap,mul_nonneg (corr_pos n).le g.le,
    mul_le_mul_of_nonneg_right x.2 g.le,mul_le_mul_of_nonneg_right y.2 g.le]

/-- The linear terms of the two offsets cancel against the removed
column. This is why the error is quadratic in the correlation. -/
private theorem shift_avg (h : VeryHigh n) (hq : q ∈ Icc (0 : ℝ) (4 * scale n))
    (hr : r ∈ Icc (0 : ℝ) (4 * scale n)) :
    |q*(1-n.p)*log (1+corr n) + n.p * shift n q r n.p +
      (1-q)*(1-n.p) * shift n q r (1-n.p)| ≤ 6 * corr n ^ 2 * scale n := by
  let k := corr n
  let u := (1-n.p)*q
  have pos : 0 < k := corr_pos n
  have rp := (scale_mem n).1
  have a : 0 ≤ u := mul_nonneg (by linarith [n.small]) hq.1
  have b : u ≤ 4*scale n := by unfold u; linarith only [hq.2,mul_nonneg n.pos.le hq.1]
  have c : u ≤ k := by unfold k; linarith only [b,h.scale_corr,rp]
  have w : 0 ≤ 1-u := by linarith only [b,h.small]
  have id : n.p * shift n q r n.p + (1-q)*(1-n.p) * shift n q r (1-n.p) =
      -(1-u)*k*q/2 - (1-u)*(k-u)*k*r/2 := by
    unfold shift silence second k u corr
    ring
  have base : q*k/2 ≤ u * log (1+k) := by
    have g := mul_le_mul_of_nonneg_left (mul_log_lower (add_pos zero_lt_one pos)) hq.1
    have e : 2*u = q*(1+k) := by unfold k u corr; ring
    linarith only [g,congrArg (· * log (1+k)) e]
  have top : u * log (1+k) ≤ q*k/2 + 2*k^2*scale n := by
    have g := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (add_pos zero_lt_one pos)) a
    have e : 2*u = q*(1+k) := by unfold k u corr; ring
    linarith only [g,congrArg (· * k) e,mul_le_mul_of_nonneg_right hq.2 (sq_nonneg k)]
  have e : (1-u)*(k-u) ∈ Icc (0:ℝ) k :=
    ⟨mul_nonneg w (sub_nonneg.mpr c),
      (mul_le_of_le_one_left (sub_nonneg.mpr c) (sub_le_self _ a)).trans (sub_le_self _ a)⟩
  have t := mul_le_mul e.2 hr.2 hr.1 pos.le
  have g := mul_le_mul c hq.2 hq.1 pos.le
  rw [add_assoc,id,mul_comm q (1-n.p)]
  change |u * log (1+k) + _| ≤ 6*k^2*scale n
  rw [abs_le]
  constructor <;> linarith only [base,top,mul_le_mul_of_nonneg_right t pos.le,
    mul_le_mul_of_nonneg_right g pos.le,mul_nonneg (mul_nonneg a pos.le) hq.1,
    mul_nonneg (mul_nonneg e.1 pos.le) hr.1,mul_nonneg (sq_nonneg k) rp.le]

theorem joint_slope (h : VeryHigh n) (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (uq : q ≤ 4 * scale n) (ur : r ≤ 4 * scale n) :
    |slopeR n 0 q r + information n| ≤ 8 * corr n ^ 2 * price n := by
  have d : 0 < 1-n.p := by linarith [n.small]
  have a := abs_le.mp (offset_shift h ⟨hq.1.le,uq⟩ ⟨hr.1.le,ur⟩ _ (Or.inl rfl))
  have b := abs_le.mp (offset_shift h ⟨hq.1.le,uq⟩ ⟨hr.1.le,ur⟩ _ (Or.inr rfl))
  have s := abs_le.mp (shift_avg h ⟨hq.1.le,uq⟩ ⟨hr.1.le,ur⟩)
  have c := mul_nonneg (sub_nonneg.mpr hq.2.le) d.le
  have e := mul_nonneg hq.1.le d.le
  have z := mul_nonneg (sq_nonneg (corr n)) (scale_mem n).1.le
  rw [slope_identity hq hr,abs_le]
  constructor <;> linarith only [z,mul_nonneg e z,s.1,s.2,
    mul_le_mul_of_nonneg_left (scale_price n) (sq_nonneg (corr n)),
    mul_le_mul_of_nonneg_left a.1 n.pos.le,mul_le_mul_of_nonneg_left a.2 n.pos.le,
    mul_le_mul_of_nonneg_left b.1 c,mul_le_mul_of_nonneg_left b.2 c]

theorem slopeQ_swap (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    slopeQ n 0 0 q r = slopeR n 0 r q := by
  have e : (fun x => weighted n 0 0 x r) = weighted n 0 0 r := by
    funext x
    simp only [weighted,zero_mul,add_zero,joint_swap n.p x r]
  have a := weighted_deriv_left n (α := 0) (β := 0) hq hr
  rw [e] at a
  exact (div_left_inj₀ (two_ne_zero : (2:ℝ) ≠ 0)).mp
    (a.unique (weighted_deriv_right n hr hq))

/-- Both prices can be kept this close to the common first approximation. -/
def Priced (n : Noise) (α : ℝ) := |α * depth n - information n| ≤ price n / 16

variable {α β x y : ℝ}

theorem Priced.range (a : Priced n α) (h : VeryHigh n) :
    63/64 * price n ≤ α ∧ α ≤ 65/64 * price n := by
  have p := price_pos n
  have k := mul_le_mul_of_nonneg_right h.deep p.le
  rw [mul_comm (depth n) _,price_depth] at k
  obtain ⟨l,u⟩ := abs_le.mp a
  constructor <;> apply le_of_mul_le_mul_right _ (depth_pos n) <;>
    linarith only [p,k,l,u,price_depth n]

theorem Priced.pos (a : Priced n α) (h : VeryHigh n) : 0 < α :=
  (mul_pos (by norm_num) (price_pos n)).trans_le (a.range h).1

private theorem approx {u v w : ℝ} (h : VeryHigh n) (a : Priced n α) (b : Priced n β)
    (hu : |u + information n| ≤ 8 * corr n ^ 2 * price n)
    (hv : |v - depth n| ≤ corr n) (hw : |w| ≤ 3 * corr n ^ 2) :
    |u + α*v - β*w - (α*depth n - information n)| ≤ price n / 16 := by
  have l := (a.pos h).le
  have m := (b.pos h).le
  have p := (price_pos n).le
  have k := (corr_pos n).le
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    mul_le_mul_of_nonneg_left (abs_le.mp hv).1 l,mul_le_mul_of_nonneg_left (abs_le.mp hv).2 l,
    mul_le_mul_of_nonneg_left (abs_le.mp hw).1 m,mul_le_mul_of_nonneg_left (abs_le.mp hw).2 m,
    mul_le_mul_of_nonneg_right (a.range h).2 k,
    mul_le_mul_of_nonneg_right (b.range h).2 (sq_nonneg (corr n)),
    mul_le_mul_of_nonneg_right h.weak p,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.weak k) p,p]

theorem approx_right (h : VeryHigh n) (a : Priced n α) (hq : q ∈ Ioo (0 : ℝ) 1)
    (uq : q ≤ 4 * scale n) (hy : Close n y) :
    |slopeR n α q (2*y) - (α*depth n - information n)| ≤ price n / 16 := by
  have k := approx h a a (joint_slope h hq (hy.mark h) uq (by linarith only [hy.upper]))
    (hy.singleton_slope h hq.1.le uq) (w := 0) (by rw [abs_zero]; positivity)
  simp only [mul_zero,sub_zero] at k
  have e : slopeR n α q (2*y) = slopeR n 0 q (2*y) +
      α * (n.p*binSlope (n.p*(2*y)) + (1-q)*(1-n.p)*binSlope ((1-n.p)*(2*y))) := by
    unfold slopeR
    ring
  rw [e]
  exact k

theorem approx_left (h : VeryHigh n) (a : Priced n α) (b : Priced n β)
    (hx : Close n x) (hy : Close n y) :
    |slopeQ n α β (2*x) (2*y) - (β*depth n - information n)| ≤ price n / 16 := by
  have k := approx h b a (joint_slope h (hy.mark h) (hx.mark h)
    (by linarith only [hy.upper]) (by linarith only [hx.upper]))
    (hx.singleton_slope h (le_refl 0) (by linarith only [(scale_mem n).1])) (hy.charge_abs h)
  rw [← slopeQ_swap (hx.mark h) (hy.mark h)] at k
  have e : slopeQ n α β (2*x) (2*y) = slopeQ n 0 0 (2*x) (2*y) +
      β * (n.p*binSlope (n.p*(2*x)) + (1-0)*(1-n.p)*binSlope ((1-n.p)*(2*x))) -
      α * binEntropy ((1-n.p)*(2*y)) := by
    unfold slopeQ
    ring
  rw [e]
  exact k

end Rati.Condensation.NoisyParity.Masks.Weak
