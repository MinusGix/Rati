/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBudget

/-!
# Keeping announcement probabilities fixed as the noise increases

Increase p while keeping the first mark and the mass of the second
announcement fixed. Each singleton cost increases by at most its
original mark probability times the increase in flip entropy. This gives
a global comparison of the balanced message entropies without
differentiating either inverse.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable {a p m u v r : ℝ}

/-- If m is twice the second announcement probability, this is the
mark needed to keep it fixed after a first mark of probability a. -/
def carried (a m p : ℝ) := m / (1 - (1-p)*a)

private theorem room (ha : a ∈ Ico (0 : ℝ) 1) (hp : 0 < p) :
    0 < 1 - (1-p)*a := by linarith only [ha.2, mul_nonneg hp.le ha.1]

theorem carried_bounds (ha : a ∈ Ico (0 : ℝ) 1) (hu : 0 < u)
    (up : u ≤ p) (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    carried a ((1-(1-u)*a)*r) p ∈ Ioc (0 : ℝ) r := by
  have pos := room ha (hu.trans_le up)
  refine ⟨div_pos (mul_pos (room ha hu) hr.1) pos, ?_⟩
  exact (div_le_iff₀ pos).mpr (by
    linarith only [mul_le_mul_of_nonneg_right up (mul_nonneg ha.1 hr.1.le)])

private theorem carried_range (ha : a ∈ Ico (0 : ℝ) 1) (hu : 0 < u)
    (up : u ≤ p) (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    carried a ((1-(1-u)*a)*r) p ∈ Ioc (0 : ℝ) (1 / 2) :=
  Ioc_subset_Ioc_right hr.2 (carried_bounds ha hu up hr)

private theorem log_bound (hp : p ∈ Ioc (0 : ℝ) (1 / 2)) (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    (log (1-p*r)-log (p*r)) - (log (1-(1-p)*r)-log ((1-p)*r)) ≤
      2 * (log (1-p)-log p) := by
  have d : 0 < 1-p := by linarith [hp.2]
  have x : 0 < 1-p*r := by nlinarith [hp.1,hp.2,hr.2]
  have y : 0 < 1-(1-p)*r := by nlinarith [hp.1,hp.2,hr.1,hr.2]
  have step := log_le_log (mul_pos hp.1 x) (show p*(1-p*r) ≤ (1-p)*(1-(1-p)*r) by
    linarith only [mul_nonneg (show 0 ≤ 1-2*p by linarith [hp.2])
      (show 0 ≤ 1-r by linarith [hr.2])])
  rw [log_mul hp.1.ne' x.ne', log_mul d.ne' y.ne'] at step
  rw [log_mul hp.1.ne' hr.1.ne', log_mul d.ne' hr.1.ne']
  linarith only [step]

private theorem combine_slopes (a b y l r : ℝ) :
    l * ((1 - a) * y / b) + (1 - a) * (r * (-y / b)) =
      (1 - a) * y / b * (l - r) := by ring

private theorem deriv_margin (ha : a ∈ Ico (0 : ℝ) 1) (hp : p ∈ Ioc (0 : ℝ) (1 / 2))
    (small : carried a m p ∈ Ioc (0 : ℝ) (1 / 2)) (cap : carried a m p ≤ r) :
    ∃ k : ℝ, 0 ≤ k ∧
      HasDerivAt (fun x => 2 * r * binEntropy x - 2 * left x a (carried a m x)) k p := by
  let y := carried a m p
  let b := 1-(1-p)*a
  have bp : 0 < b := room ha hp.1
  have d : 0 < 1-p := by linarith [hp.2]
  have yp : 0 < y := small.1
  have ys : y ≤ 1 / 2 := small.2
  have y' : HasDerivAt (carried a m) (-(y*a)/b) p := by
    have k := ((((hasDerivAt_id' p).const_sub 1).mul_const a).const_sub 1)
    refine ((hasDerivAt_const p m).div k bp.ne').congr_deriv ?_
    change (0*b - m*(-(-1*a))) / b^2 = -((m/b)*a)/b
    field_simp
    ring
  have x' : HasDerivAt (fun x => x * carried a m x) ((1-a)*y/b) p := by
    refine ((hasDerivAt_id' p).mul y').congr_deriv ?_
    change 1*y + p*(-(y*a)/b) = _
    field_simp
    unfold b
    ring
  have z' : HasDerivAt (fun x => (1-x) * carried a m x) (-y/b) p := by
    refine (((hasDerivAt_id' p).const_sub 1).mul y').congr_deriv ?_
    change -1*y + (1-p)*(-(y*a)/b) = _
    field_simp
    unfold b
    ring
  have dx := hasDerivAt_binEntropy (mul_pos hp.1 yp).ne'
    (show p*y < 1 by nlinarith [hp.1,hp.2]).ne
  have dz := hasDerivAt_binEntropy (mul_pos d yp).ne'
    (show (1-p)*y < 1 by nlinarith [hp.1,hp.2]).ne
  have h := (dx.comp p x').add ((dz.comp p z').const_mul (1-a))
  let w := (1-a)*y/b
  let g := (log (1-p*y) - log (p*y)) - (log (1-(1-p)*y) - log ((1-p)*y))
  let l := log (1-p) - log p
  refine ⟨2 * r * l - w * g,?_,?_⟩
  · have nonneg : 0 ≤ l := sub_nonneg.mpr (log_le_log hp.1 (by linarith [hp.2]))
    have low : 0 ≤ w := div_nonneg (mul_nonneg (sub_pos.mpr ha.2).le yp.le) bp.le
    have up : w ≤ r := le_trans ((div_le_iff₀ bp).mpr (show (1-a)*y ≤ y*b by
      unfold b; linarith only [mul_nonneg (mul_nonneg hp.1.le ha.1) yp.le])) cap
    linarith only [mul_le_mul_of_nonneg_left (show g ≤ 2*l from log_bound hp small) low,
      mul_le_mul_of_nonneg_right up nonneg]
  · have eq : (fun x => 2 * r * binEntropy x - 2 * left x a (carried a m x)) =
        fun x => 2 * r * binEntropy x - (binEntropy (x * carried a m x) +
          (1-a) * binEntropy ((1-x) * carried a m x)) := by funext x; unfold left; ring
    rw [eq]
    have h' := (hasDerivAt_binEntropy hp.1.ne' (by linarith [hp.2])).const_mul (2 * r)
    refine (h'.sub h).congr_deriv ?_
    refine congrArg (2 * r * l - ·) ?_
    exact combine_slopes a b y _ _

/-- When the announcement mass is held fixed, the cost of the change
in noise is at most the original mark rate times the flip entropy change. -/
theorem carried_growth (ha : a ∈ Ico (0 : ℝ) 1) (hu : 0 < u) (hv : v ≤ 1 / 2) (up : u ≤ v)
    (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    left v a (carried a ((1-(1-u)*a)*r) v) - left u a r ≤
      r * (binEntropy v - binEntropy u) := by
  let m := (1-(1-u)*a)*r
  let f := fun x => 2 * r * binEntropy x - 2 * left x a (carried a m x)
  have step (x) (hx : x ∈ Icc u v) : 0 ≤ deriv f x ∧ DifferentiableAt ℝ f x := by
    obtain ⟨k,nonneg,h⟩ := deriv_margin ha ⟨hu.trans_le hx.1,hx.2.trans hv⟩
      (carried_range ha hu hx.1 hr) (carried_bounds ha hu hx.1 hr).2
    exact ⟨nonneg.trans_eq h.deriv.symm,h.differentiableAt⟩
  have mono : MonotoneOn f (Icc u v) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (step x hx).2.continuousAt.continuousWithinAt)
      (fun x hx => (step x (interior_subset hx)).2.differentiableWithinAt)
      (fun x hx => (step x (interior_subset hx)).1)
  have h := mono (left_mem_Icc.mpr up) (right_mem_Icc.mpr up) up
  have eq : carried a m u = r := mul_div_cancel_left₀ _ (room ha hu).ne'
  unfold f at h
  rw [eq] at h
  linarith only [h]

/-- Holding the announcement mass fixed preserves affordability. -/
theorem carried_le (ha : a ∈ Ico (0 : ℝ) 1) (hu : 0 < u) (hv : v ≤ 1 / 2) (up : u ≤ v)
    (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    left v a (carried a ((1-(1-u)*a)*r) v) - binEntropy v / 2 ≤
      left u a r - binEntropy u / 2 := by
  have hv' : v ≤ 2⁻¹ := by simpa using hv
  have inc := binEntropy_strictMonoOn.monotoneOn ⟨hu.le,up.trans hv'⟩ ⟨hu.le.trans up,hv'⟩ up
  linarith only [carried_growth ha hu hv up hr,mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.mpr inc)]

variable (n : Noise) {t : ℝ}

/-- The first mark stays below a quarter at every budget of interest.
The worst noise for the comparison is one half. -/
theorem first_cap (ht : t ∈ budgets n) : firstMark n t ≤ 1 / 4 := by
  have eighth : log 2 < 2 * binEntropy (1 / 8) := by
    have h := log_neg (by positivity)
      (show (2 : ℝ)^4 * (1 / 8) * (7/8)^7 < 1 by norm_num)
    simp (disch := positivity) only [log_mul, log_pow] at h
    norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
    linarith
  have le := carried_le (a := 0) (v := 1 / 2) (r := 1 / 4) (by norm_num)
    n.pos le_rfl (by linarith [n.small]) (by norm_num)
  have half : binEntropy (1 / 2) = log 2 := binEntropy_eq_log_two.mpr (by norm_num)
  norm_num [carried,left,half] at le
  refine (fill_le_iff n ht zero_lt_one (by norm_num)).mpr ?_
  simp only [left,sub_zero,one_mul]
  linarith only [le,eighth,ht.2]

theorem second_cap (ht : t ∈ budgets n) : secondMark n t ≤ 1 / 2 := by
  have quarter : 2 * log 2 < 3 * binEntropy (1 / 4) := by
    have h := log_neg (by positivity)
      (show (2 : ℝ)^8 * (1 / 4)^3 * (3/4)^9 < 1 by norm_num)
    simp (disch := positivity) only [log_mul, log_pow] at h
    norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
    linarith
  have le := binEntropy_strictMonoOn.monotoneOn (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 2⁻¹)
    (show (1-n.p)*(1 / 2) ∈ Icc (0 : ℝ) 2⁻¹ from
      ⟨by linarith [n.small],by linarith [n.pos]⟩) (by linarith [n.small])
  have h := strictConcave_binEntropy.concaveOn.2
    (show n.p ∈ Icc (0:ℝ) 1 from ⟨n.pos.le,by linarith [n.small]⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, add_zero, binEntropy_zero,mul_comm (1 / 2:ℝ) n.p] at h
  refine (fill_le_iff n ht (first_spec n ht).1.2 (by norm_num)).mpr ?_
  apply le_trans _ (left_anti n (first_cap n ht) (by norm_num))
  unfold left
  linarith only [ht.2,quarter,le,h,binEntropy_le_log_two (p := n.p)]

/-- At the AND budget the optimal residual joint cost is nonincreasing
in the noise. The comparison uses a rule with the same message law. -/
theorem remaining_end_le {n' : Noise} (up : n.p ≤ n'.p) :
    remaining n' (binEntropy n'.p / 2) ≤ remaining n (binEntropy n.p / 2) := by
  let t := binEntropy n.p / 2
  let q := firstMark n t
  let r := secondMark n t
  let m := (1-(1-n.p)*q)*r
  let y := carried q m n'.p
  obtain ⟨hq,b⟩ := first_spec n (end_mem n)
  obtain ⟨hr,a⟩ := second_spec n (end_mem n)
  have qr : q ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨(first_zero n).symm.trans_lt
      (first_strict n (start_mem n) (end_mem n) (budget_pos n)),
      (first_cap n (end_mem n)).trans (by norm_num)⟩
  have rr : r ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨(second_zero n).symm.trans_lt
      (second_strict n (start_mem n) (end_mem n) (budget_pos n)),
      second_cap n (end_mem n)⟩
  have high : n'.p ≤ 1 / 2 := by linarith [n'.small]
  have l := carried_le hq n.pos high up rr
  have k := carried_le (a := 0) (by norm_num) n.pos high up qr
  simp only [carried,mul_zero,sub_zero,one_mul,div_one,left_zero] at k
  have hleft : left n'.p q y ≤ binEntropy n'.p / 2 := by
    rw [a,sub_self] at l
    exact sub_nonpos.mp l
  have hright : side n'.p q ≤ binEntropy n'.p / 2 := by
    change side n.p q = _ at b
    rw [b,sub_self] at k
    exact sub_nonpos.mp k
  have yr : y ∈ Ioc (0 : ℝ) (1 / 2) := carried_range hq n.pos up rr
  apply le_trans (remaining_le n' (end_mem n') (Ico_subset_Icc_self hq)
    ⟨yr.1.le,by linarith [yr.2]⟩ hright hleft)
  have same : second n'.p q y = second n.p q r := by
    unfold second y carried
    rw [mul_div_cancel₀ _ (room hq n'.pos).ne']
  change left n.p q r = _ at a
  change side n.p q = _ at b
  change joint n'.p q y ≤ joint n.p q r
  unfold joint entropy
  rw [same]
  linarith only [hleft,hright,a,b]

end Rati.Condensation.NoisyParity.Masks.Priority
