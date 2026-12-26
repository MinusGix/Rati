/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionShape

/-!
# The product and shared prediction regimes meet smoothly
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

open Filter Topology

variable (n : Noise) {t : ℝ}

/-- Two independent flips at this rate cause disagreement p. -/
def splitPoint (p : ℝ) := (1 - √(1-2*p))/2

theorem split_eq : 2 * splitPoint n.p * (1 - splitPoint n.p) = n.p := by
  unfold splitPoint
  linarith only [sq_sqrt (show 0 ≤ 1-2*n.p by linarith only [n.small])]

theorem split_mem : splitPoint n.p ∈ Ioo (n.p / 2) n.p := by
  have half : splitPoint n.p < 1/2 := by
    unfold splitPoint
    linarith only [sqrt_pos.mpr (show 0 < 1-2*n.p by linarith only [n.small])]
  have pos : 0 < splitPoint n.p := by nlinarith only [split_eq n,n.pos,sq_nonneg (splitPoint n.p)]
  constructor
  · linarith only [split_eq n,sq_pos_of_pos pos]
  linarith only [split_eq n,mul_pos pos (sub_pos.mpr half)]

theorem product_iff (ht : t ≤ n.p) :
    2 * t * (1 - t) ≤ n.p ↔ t ≤ splitPoint n.p := by
  have pos : 0 < 1 - splitPoint n.p - t := by linarith only [ht,(split_mem n).2,n.small]
  constructor
  · intro h
    by_contra! k
    linarith only [h,split_eq n,mul_pos pos (sub_pos.mpr k)]
  intro h
  linarith only [split_eq n,mul_nonneg pos.le (sub_nonneg.mpr h)]

theorem low_cost (h : t ≤ splitPoint n.p) :
    cost n.p t = binEntropy n.p - binEntropy t := by
  have ht := h.trans (split_mem n).2.le
  exact cost_product n ht ((product_iff n ht).mpr h)

theorem split_join : cost n.p (splitPoint n.p) = shared n.p (splitPoint n.p) := by
  have mem := split_mem n
  have pos := (half_pos n.pos).trans mem.1
  have cont : Continuous (shared n.p) := by unfold shared flip; fun_prop
  have h : ContinuousAt (cost n.p) (splitPoint n.p) :=
    (continuous_cost n).continuousAt (Icc_mem_nhds pos mem.2)
  have eq : cost n.p =ᶠ[𝓝[>] (splitPoint n.p)] shared n.p := by
    filter_upwards [Ioc_mem_nhdsGT mem.2] with x hx
    exact cost_shared n hx.2 (lt_of_not_ge (mt (product_iff n hx.2).mp hx.1.not_ge))
  exact tendsto_nhds_unique (h.mono_left nhdsWithin_le_nhds)
    ((cont.continuousAt.mono_left nhdsWithin_le_nhds).congr' eq.symm)

theorem high_cost (h : t ∈ Icc (splitPoint n.p) n.p) :
    cost n.p t = shared n.p t := by
  rcases h.1.eq_or_lt with e|l
  · rw [← e,split_join]
  exact cost_shared n h.2 (lt_of_not_ge (mt (product_iff n h.2).mp l.not_ge))

/-- First derivatives with respect to the prediction error. -/
def logOdds (t : ℝ) := log (1-t) - log t

theorem flip_pos (h : t ∈ Icc (splitPoint n.p) n.p) :
    flip n.p t ∈ Ioo (0 : ℝ) (1/2) := by
  have pos : 0 < 1-n.p := by linarith only [n.small]
  exact ⟨div_pos (sub_pos.mpr ((split_mem n).1.trans_le h.1)) pos,
    (div_lt_iff₀ pos).mpr (by linarith only [h.2,n.small])⟩

theorem low_deriv (h : t ∈ Ioc 0 (splitPoint n.p)) :
    HasDerivWithinAt (cost n.p) (-logOdds t) (Icc 0 (splitPoint n.p)) t := by
  have d := (hasDerivAt_binEntropy h.1.ne'
    (by linarith only [h.2,(split_mem n).2,n.small])).const_sub (binEntropy n.p)
  exact d.hasDerivWithinAt.congr (fun _ e => low_cost n e.2) (low_cost n h.2)

theorem high_deriv (h : t ∈ Icc (splitPoint n.p) n.p) :
    HasDerivWithinAt (cost n.p) (logOdds t - logOdds (flip n.p t))
      (Icc (splitPoint n.p) n.p) t := by
  have pos : 0 < t := ((half_pos n.pos).trans (split_mem n).1).trans_le h.1
  have den : 0 < 1-n.p := by linarith only [n.small]
  have d : HasDerivAt (flip n.p) (1/(1-n.p)) t :=
    ((hasDerivAt_id' t).sub_const (n.p/2)).div_const (1-n.p)
  have k := (hasDerivAt_binEntropy (flip_pos n h).1.ne'
    (by linarith only [(flip_pos n h).2])).comp t d
  have a := (hasDerivAt_binEntropy pos.ne' (by linarith only [h.2,n.small])).sub
    ((k.const_mul (1-n.p)).add_const (n.p*log 2))
  have b : HasDerivAt (shared n.p) (logOdds t - logOdds (flip n.p t)) t := by
    convert a using 1
    · rfl
    unfold logOdds
    field_simp
  exact b.hasDerivWithinAt.congr (fun _ e => high_cost n e) (high_cost n h)

theorem split_odds : logOdds (flip n.p (splitPoint n.p)) = 2 * logOdds (splitPoint n.p) := by
  let x := splitPoint n.p
  have pos : 0 < x := (half_pos n.pos).trans (split_mem n).1
  have den : 0 < 1-n.p := by linarith only [n.small]
  have other : 0 < 1-x := by linarith only [show x < n.p from (split_mem n).2,n.small]
  have m : flip n.p x = x^2/(1-n.p) := by
    unfold flip
    congr 1
    linarith only [show 2*x*(1-x) = n.p from split_eq n]
  have r : 1-flip n.p x = (1-x)^2/(1-n.p) := by
    rw [m,one_sub_div den.ne']
    congr 1
    linarith only [show 2*x*(1-x) = n.p from split_eq n]
  change log (1-flip n.p x) - log (flip n.p x) = 2 * (log (1-x) - log x)
  rw [r,m,log_div (by positivity) den.ne',log_div (by positivity) den.ne',log_pow,log_pow]
  push_cast
  ring

/-- The two distinct formulae have exactly the same slope at the join. -/
theorem split_deriv : HasDerivAt (cost n.p) (-logOdds (splitPoint n.p)) (splitPoint n.p) := by
  have pos := (half_pos n.pos).trans (split_mem n).1
  have h := high_deriv n ⟨le_rfl,(split_mem n).2.le⟩
  rw [split_odds,show ∀ a : ℝ, a - 2*a = -a by intro; ring] at h
  have c := (low_deriv n ⟨pos,le_rfl⟩).union h
  apply c.hasDerivAt
  apply Filter.mem_of_superset (Icc_mem_nhds pos (split_mem n).2)
  intro t ht
  exact (le_total t (splitPoint n.p)).imp (fun l => ⟨ht.1,l⟩) (fun l => ⟨l,ht.2⟩)

end Rati.Condensation.NoisyParity.Words.Distortion
