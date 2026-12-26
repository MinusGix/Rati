/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionSplit

/-!
# A price per mistake and the first marginal price
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

open Filter Topology

variable (n : Noise) {t u w : ℝ}

/-- Cost plus a charge w in nats for each (averaged) mistake. -/
def priced (p w t : ℝ) := cost p t + w * t

/-- On the shared-guess branch. -/
def premium (p t : ℝ) := t * (1-t-p/2) / ((1-t)*(t-p/2))

theorem premium_pos (ht : t ∈ Icc (splitPoint n.p) n.p) : 0 < premium n.p t := by
  have lo := sub_pos.mpr ((split_mem n).1.trans_le ht.1)
  have hi : 0 < 1-t-n.p/2 := by linarith only [ht.2,n.small]
  have l : 0 < t := by linarith only [lo,n.pos]
  have h : 0 < 1-t := by linarith only [ht.2,n.small]
  unfold premium
  positivity

theorem premium_log (ht : t ∈ Icc (splitPoint n.p) n.p) :
    log (premium n.p t) = logOdds (flip n.p t) - logOdds t := by
  have lo := sub_pos.mpr ((split_mem n).1.trans_le ht.1)
  have hi : 0 < 1-t-n.p/2 := by linarith only [ht.2,n.small]
  have l : 0 < t := by linarith only [lo,n.pos]
  have h : 0 < 1-t := by linarith only [ht.2,n.small]
  have d : 0 < 1-n.p := by linarith only [n.small]
  have a : 1-flip n.p t = (1-t-n.p/2)/(1-n.p) := by
    rw [flip,one_sub_div d.ne']
    congr 1
    ring
  unfold logOdds premium
  rw [log_div (by positivity) (by positivity),log_mul l.ne' hi.ne',log_mul h.ne' lo.ne',a,
    flip,log_div hi.ne' d.ne',log_div lo.ne' d.ne']
  ring

theorem low_price (h : t ∈ Ioc 0 (splitPoint n.p)) :
    HasDerivWithinAt (cost n.p) (-logOdds t) (Icc 0 n.p) t := by
  rcases h.2.eq_or_lt with e|l
  · subst t
    exact (split_deriv n).hasDerivWithinAt
  exact (low_deriv n h).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h.1 l))

theorem high_price (h : t ∈ Icc (splitPoint n.p) n.p) :
    HasDerivWithinAt (cost n.p) (-log (premium n.p t)) (Icc 0 n.p) t := by
  rw [premium_log n h,neg_sub]
  rcases h.1.eq_or_lt with e|l
  · rw [← e,split_odds,show ∀ a : ℝ, a - 2*a = -a by intro; ring]
    exact (split_deriv n).hasDerivWithinAt
  apply (high_deriv n h).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds l)] with x i j
  exact ⟨(le_of_lt j),i.2⟩

/-- The least price at which a demand for better accuracy can
start to change the optimal cost. -/
def entryPrice (p : ℝ) := log ((2-3*p)/(1-p))

theorem price_at_free : log (premium n.p n.p) = entryPrice n.p := by
  have p := n.pos
  have h : 0 < 1-n.p := by linarith only [n.small]
  have a : 0 < n.p - n.p/2 := by linarith only [p]
  unfold entryPrice premium
  congr 1
  field_simp
  ring

theorem entry_pos : 0 < entryPrice n.p := by
  apply log_pos
  rw [lt_div_iff₀ (by linarith only [n.small])]
  linarith only [n.small]

theorem price_at_split : log (premium n.p (splitPoint n.p)) = logOdds (splitPoint n.p) := by
  rw [premium_log n ⟨le_rfl,(split_mem n).2.le⟩,split_odds]
  ring

/-- A tangent certifies a unique minimizer throughout the active interval. -/
theorem priced_min (h : t ∈ Icc 0 n.p) (d : HasDerivWithinAt (cost n.p) (-w) (Icc 0 n.p) t)
    (k : u ∈ Icc 0 n.p) (ne : u ≠ t) : priced n.p w t < priced n.p w u := by
  unfold priced
  rcases ne.lt_or_gt with l|l
  · have b := (strictly_convex n).slope_lt_of_hasDerivWithinAt k h l d
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr l)] at b
    linarith only [b]
  have b := (strictly_convex n).lt_slope_of_hasDerivWithinAt h k l d
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr l)] at b
  linarith only [b]

/-- The price boundary is a corner. The right slope is zero. -/
theorem free_min (hw : w ≤ entryPrice n.p) (hu : u ∈ Ico 0 n.p) :
    priced n.p w n.p < priced n.p w u := by
  have d := high_price n ⟨(split_mem n).2.le,le_rfl⟩
  rw [price_at_free] at d
  have h := priced_min n ⟨n.pos.le,le_rfl⟩ d ⟨hu.1,hu.2.le⟩ hu.2.ne
  unfold priced at *
  linarith only [h,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu.2.le)]

/-- Sharp linear price of reducing the mean error below p. -/
theorem free_line (h : t ∈ Ico 0 n.p) :
    binaryRate n.p + entryPrice n.p * (n.p-t) < cost n.p t := by
  have a := free_min n le_rfl h
  rw [priced,priced,cost_free] at a
  linarith only [a]

end Rati.Condensation.NoisyParity.Words.Distortion
