/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeak
import Rati.Condensation.ParityJointVariation

/-!
# How fast the balanced marks move with budget

Only budgets up to the old minimum matter. On the priority branch
this places both marks in intervals with uniformly positive slopes.
All endpoint comparisons are rational entropy or logarithm bounds.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Budget
open Real Set Rati.Condensation.Bracket

/-- No budget higher than the better of the gate and silence is needed. -/
def range (n : Noise) := Icc (0 : ℝ) n.target

variable {n : Noise} {t u : ℝ}

theorem budget (ht : t ∈ range n) : t ∈ budgets n :=
  ⟨ht.1,ht.2.trans (min_le_left _ _)⟩

theorem target_nonneg (n : Noise) : 0 ≤ n.target :=
  le_min (budget_pos n).le (Weak.info_pos n).le

theorem value_mem (n : Noise) : pinScore n ∈ range n := by
  refine ⟨?_,(pinScore_minimum n).2 (Set.mem_insert _ _)⟩
  rcases le_total n.p star.p with h|h
  · rw [pinScore_before n h]
    exact (budget_pos n).le
  exact (pinScore_pinned n h).pos.le

private theorem exact_rat (q : ℚ) : Holds ⟨q,q⟩ q := ⟨le_rfl,le_rfl⟩

theorem high_noise (hi : star.p ≤ n.p) : 0.158 ≤ n.p :=
  le_trans (by norm_num [pLo]) (star.noise.1.le.trans hi)

theorem high_entropy (hi : star.p ≤ n.p) : 0.4374 ≤ binEntropy n.p := by
  have l := (exact_rat 0.4374).lt
    (binary_spec (show (0.1589 : ℚ) ∈ Ioo 0 1 by decide +kernel)) (by decide +kernel)
  norm_num at l
  have p : 0.1589 ≤ n.p := le_trans (by norm_num [pLo]) (star.noise.1.le.trans hi)
  exact le_trans (by norm_num; exact l.le)
    (binEntropy_strictMonoOn.monotoneOn (by norm_num) ⟨n.pos.le,by linarith [n.small]⟩ p)

theorem info_cap (hi : star.p ≤ n.p) : Weak.information n ≤ 0.256 := by
  unfold Weak.information
  linarith only [Weak.ln_two.2,high_entropy hi]

private theorem caps : 0.2311 ≤ side 0.158 0.138 ∧ 0.2311 ≤ left 0.158 0.138 0.162 := by
  have h := Trial.estimates 0.158 0.138 0.162
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have x := (exact_rat 0.2311).lt h.2.1 (by decide +kernel)
  have y := (exact_rat 0.2311).lt h.1 (by decide +kernel)
  norm_num at x y ⊢
  exact ⟨x.le,y.le⟩

/-- The range of the two inverses for *all* budgets under the old
minimum, on the entire branch where the ordered flags matter. -/
theorem marks (hi : star.p ≤ n.p) (ht : t ∈ range n) :
    firstMark n t ≤ 0.138 ∧ secondMark n t ≤ 0.162 := by
  have tmax : t ≤ 0.2311 := by
    obtain ⟨l,r⟩ := le_min_iff.mp ht.2
    linarith only [l,r,Weak.ln_two.2]
  let m : Noise := ⟨0.158,by norm_num,by norm_num⟩
  have up : m.p ≤ n.p := high_noise hi
  have q := left_noise up (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (0.138 : ℝ) ∈ Icc 0 1)
  have r := left_noise up (by norm_num : (0.138 : ℝ) ∈ Icc 0 1)
    (by norm_num : (0.162 : ℝ) ∈ Icc 0 1)
  rw [left_zero m.p] at q
  have l : firstMark n t ≤ 0.138 :=
    (fill_le_iff n (budget ht) zero_lt_one (by norm_num)).mpr ((tmax.trans caps.1).trans q)
  exact ⟨l,(fill_le_iff n (budget ht) (first_spec n (budget ht)).1.2 (by norm_num)).mpr
    (((tmax.trans caps.2).trans r).trans (left_anti n l (by norm_num)))⟩

variable {x y c a : ℝ}

/-- A lower slope at the larger endpoint bounds every secant,
including one starting at the zero mark. -/
private theorem slope (l : 0 ≤ x) (le : x ≤ y) (r : y ≤ c) (u : c < 1) :
    binSlope c * (y-x) ≤ binEntropy y - binEntropy x := by
  rcases le.eq_or_lt with rfl|lt
  · simp
  have d (z) (hz : z ∈ Ioo x y) : HasDerivAt binEntropy (binSlope z) z :=
    hasDerivAt_binEntropy (l.trans_lt hz.1).ne' ((hz.2.trans_le r).trans u).ne
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope _ _ lt binEntropy_continuous.continuousOn d
  have b : binSlope c ≤ binSlope z := sub_le_sub
    (log_le_log (sub_pos.mpr u) (sub_le_sub_left (hz.2.le.trans r) _))
    (log_le_log (l.trans_lt hz.1) (hz.2.le.trans r))
  exact (mul_le_mul_of_nonneg_right b (sub_nonneg.mpr lt.le)).trans_eq
    ((eq_div_iff (sub_pos.mpr lt).ne').mp e)

private def twiceSlope (n : Noise) (c : ℝ) :=
  n.p*binSlope (n.p*c) + (1-n.p)*binSlope ((1-n.p)*c)

/-- In twice the singleton slope, the two terms containing the log
of a bit probability combine to give the flip entropy. -/
private theorem slope_floor (hi : star.p ≤ n.p) (hc : c ∈ Ioo (0 : ℝ) 1) :
    log ((1-0.842*c)/c) + 0.4374 ≤ twiceSlope n c := by
  have l : 0 < 1-n.p := by linarith only [n.small]
  have m : 0 < 1-0.842*c := by linarith only [hc.2]
  have h {z : ℝ} (hz : 0 < z) (le : z ≤ 0.842) :
      z * log (1-0.842*c) ≤ z * log (1-z*c) :=
    mul_le_mul_of_nonneg_left
      (log_le_log m (sub_le_sub_left (mul_le_mul_of_nonneg_right le hc.1.le) _)) hz.le
  have e := high_entropy hi
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog,negMulLog] at e
  rw [twiceSlope,binSlope,binSlope,log_div m.ne' hc.1.ne',log_mul n.pos.ne' hc.1.ne',
    log_mul l.ne' hc.1.ne']
  linarith only [e,h n.pos (by linarith only [n.small]),h l (by linarith only [high_noise hi])]

private theorem slope_left (hi : star.p ≤ n.p) :
    2.28 ≤ twiceSlope n 0.138 := by
  have k := (exact_rat 1.85).lt
    (ln_spec (show (0 : ℚ) < (1-0.842*0.138)/0.138 by norm_num)) (by decide +kernel)
  have f := slope_floor hi (show (0.138 : ℝ) ∈ Ioo 0 1 by norm_num)
  norm_num at k f
  linarith only [k,f]

private theorem slope_right (hi : star.p ≤ n.p) :
    2.107 ≤ twiceSlope n 0.162 := by
  have k := (exact_rat 1.67).lt
    (ln_spec (show (0 : ℚ) < (1-0.842*0.162)/0.162 by norm_num)) (by decide +kernel)
  have f := slope_floor hi (show (0.162 : ℝ) ∈ Ioo 0 1 by norm_num)
  norm_num at k f
  linarith only [k,f]

/-- The change in the second singleton due to preemption. -/
private theorem lost_slope (hi : star.p ≤ n.p) :
    (1-n.p)*binSlope ((1-n.p)*0.162) ≤ 1.684 := by
  have k := (ln_spec (show (0 : ℚ) < 0.842*0.162 by norm_num)).neg.lt (exact_rat 2)
    (by decide +kernel)
  have l : 0 < 1-n.p := by linarith only [n.small]
  have u : 1-n.p ≤ 0.842 := by linarith only [high_noise hi]
  have pos := mul_pos l (show (0 : ℝ) < 0.162 by norm_num)
  have a := log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 0.842) l)
  rw [log_div (by norm_num) l.ne',le_sub_iff_add_le,le_div_iff₀ l] at a
  have b : -log ((0.842 : ℝ)*0.162) < 2 := by norm_num at k ⊢; exact k
  rw [log_mul (by norm_num) (by norm_num)] at b
  rw [binSlope,log_mul l.ne' (by norm_num)]
  have t := log_nonpos (by linarith only [u] : 0 ≤ 1-(1-n.p)*0.162) (sub_le_self _ pos.le)
  linarith only [u,a,mul_le_mul_of_nonneg_left t l.le,mul_le_mul_of_nonneg_left b.le l.le]

private theorem left_secant (n : Noise) (ha : a ≤ 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (l : 0 ≤ x) (xy : x ≤ y) (u : y ≤ c) :
    (twiceSlope n c - a*((1-n.p)*binSlope ((1-n.p)*c))) * (y-x) ≤
      2 * (left n.p a y - left n.p a x) := by
  have f {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :=
    slope (mul_nonneg hd.1.le l) (mul_le_mul_of_nonneg_left xy hd.1.le)
      (mul_le_mul_of_nonneg_left u hd.1.le)
      ((mul_le_of_le_one_right hd.1.le hc.2.le).trans_lt hd.2)
  have h := f (show n.p ∈ Ioo (0 : ℝ) 1 from ⟨n.pos,by linarith [n.small]⟩)
  have k := f (show 1-n.p ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [n.small],by linarith [n.pos]⟩)
  unfold twiceSlope left
  linarith only [h,mul_le_mul_of_nonneg_left k (sub_nonneg.mpr ha)]

private theorem charge (hi : star.p ≤ n.p) (hy : y ∈ Icc (0 : ℝ) 0.162) :
    binEntropy ((1-n.p)*y) ≤ 0.4 := by
  have e := (binary_spec (show (0.842*0.162 : ℚ) ∈ Ioo 0 1 by decide +kernel)).lt
    (exact_rat 0.4) (by decide +kernel)
  have bound : binEntropy (0.842*0.162) ≤ 0.4 := by norm_num at e ⊢; exact e.le
  have l : 0 ≤ 1-n.p := by linarith [n.small]
  have u := mul_le_mul (show 1-n.p ≤ 0.842 by linarith only [high_noise hi]) hy.2 hy.1
    (by norm_num)
  exact (binEntropy_strictMonoOn.monotoneOn ⟨mul_nonneg l hy.1,u.trans (by norm_num)⟩
    (by norm_num) u).trans bound

/-- The total change in the two marks is at most 2.14 times the
budget change in nats. This includes starting at zero. -/
theorem mark_motion (hi : star.p ≤ n.p) (ht : t ∈ range n) (hu : u ∈ range n) (le : t ≤ u) :
    firstMark n u - firstMark n t + (secondMark n u - secondMark n t) ≤ 2.14 * (u-t) := by
  have lt := budget ht
  have lu := budget hu
  obtain ⟨q,b⟩ := first_spec n lt
  obtain ⟨r,a⟩ := second_spec n lt
  have dx := (first_strict n).monotoneOn lt lu le
  have dy := (second_strict n).monotoneOn lt lu le
  obtain ⟨x,y⟩ := marks hi hu
  have B := left_secant n zero_le_one (by norm_num) q.1 dx x
  rw [left_zero,left_zero,b,(first_spec n lu).2] at B
  have L : 1.14 * (firstMark n u - firstMark n t) ≤ u-t := by
    linarith only [B,mul_le_mul_of_nonneg_right (slope_left hi) (sub_nonneg.mpr dx)]
  have h := left_secant n q.2.le (by norm_num) r.1 dy y
  have loss := mul_le_mul_of_nonneg_left (lost_slope hi) q.1
  have s : 1.87 ≤ twiceSlope n 0.162 -
      firstMark n t * ((1-n.p)*binSlope ((1-n.p)*0.162)) := by
    linarith only [slope_right hi,loss,dx,x]
  have d := mul_le_mul_of_nonneg_right s (sub_nonneg.mpr dy)
  have c := mul_le_mul_of_nonneg_left
    (charge hi ⟨(second_spec n lu).1.1,y⟩) (sub_nonneg.mpr dx)
  have A := (second_spec n lu).2
  unfold left at a A h
  linarith only [a,A,d,h,c,L,le]

end Rati.Condensation.NoisyParity.Masks.Priority.Budget
