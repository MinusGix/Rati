/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PowerClock

/-! # Complete score profiles on a power clock

An arbitrary continuous target in relative observation count can
be drawn in the clock's own coordinates by inverting its growth
exponent. The square-root factor restores the raw score scale.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {S T Y Z : ℕ → ℝ} {x y c β ε δ r : ℝ} {f : ℝ → ℝ}
  {i j n m : ℕ}
open LogEpoch

theorem Universal.power (h : Universal S T) (hc : PowerClock T β c) :
    PrefixSupport (fun n => S n / √(T n)) := by
  intro f hf δ hd ε he
  let g := fun x : ℝ => f (x ^ β⁻¹)
  have hb := hc.exponent
  have hg : ContinuousOn g (Icc 0 1) :=
    hf.comp (continuous_rpow_const (inv_pos.mpr hb).le).continuousOn fun _ hx =>
      ⟨rpow_nonneg hx.1 _, rpow_le_one hx.1 hx.2 (inv_pos.mpr hb).le⟩
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) _ (half_pos he)
  let d := δ ^ β / 2
  have hp : 0 < d := by unfold d; positivity
  have hs := h (fun x => g x * √x) (hg.mul continuous_sqrt.continuousOn)
    (by simp) (ε / 2 * √d) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.relative hd (lt_min hη hp))
  have ht : Tendsto (fun j => start j ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp start_top
  refine frequently_atTop.mpr fun k => ?_
  obtain ⟨i, hi, hr⟩ := (hs.and_eventually (ht.eventually
    (eventually_gt_atTop (T (max N k))))).exists
  obtain ⟨m, hm, hm', hm''⟩ := hc.toClock.last_before hr
  refine ⟨m + 1, (le_max_right _ _).trans (hm.trans (Nat.le_succ _)), fun j hj hl => ?_⟩
  have hq := hN m ((le_max_left _ _).trans hm) _ ⟨hm'.le, hm''⟩ j hj hl
  have hv := (hc.mono (Nat.le_of_lt_succ hj)).trans_lt hm'
  have hb' := zero_lt_two.trans_le (start_ge i)
  have ht' := relative_mem hj
  have hx := rpow_le_rpow hd.le hl hb.le
  have hu' : d * start i ^ 2 ≤ T j := by
    rw [← le_div_iff₀ (by positivity : 0 < start i ^ 2)]
    have hy := (abs_lt.mp (lt_min_iff.mp hq).2).1
    unfold d at *
    linarith only [hy, hx]
  have h₁ := rescale_score hb' hp (half_pos he) hu' (hi j hv)
  have h₂ := hu _ ⟨(div_pos (hc.pos j) (sq_pos_of_pos hb')).le,
      (div_le_one (sq_pos_of_pos hb')).mpr hv.le⟩ _
    ⟨rpow_nonneg ht'.1.le _, rpow_le_one ht'.1.le ht'.2 hb.le⟩
    (by rw [Real.dist_eq]; exact (lt_min_iff.mp hq).1)
  change dist (g _) (f ((relativeIndex j (m + 1) ^ β) ^ β⁻¹)) < _ at h₂
  rw [rpow_rpow_inv ht'.1.le hb.ne', Real.dist_eq] at h₂
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

theorem PrefixSupport.transfer (h : PrefixSupport Y)
    (he : Tendsto (fun i => Z i - Y i) atTop (𝓝 0)) : PrefixSupport Z := by
  intro f hf δ hd ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp he _ (half_pos hε))
  refine ((h f hf δ hd _ (half_pos hε)).and_eventually (relative_late hd N)).mono
    fun n hn j hj hv => ?_
  have hh := hN j (hn.2 _ hv)
  rw [Real.dist_eq, sub_zero] at hh
  exact (abs_sub_le _ (Y j) _).trans_lt
    ((add_lt_add hh (hn.1 j hj hv)).trans_eq (add_halves ε))

theorem PrefixSupport.neg (h : PrefixSupport Y) : PrefixSupport (fun i => -Y i) := by
  intro f hf δ hd ε he
  refine (h (fun x => -f x) hf.neg δ hd ε he).mono fun n hn j hj hv => ?_
  rw [← abs_neg, neg_sub, sub_neg_eq_add, add_comm]
  simpa only [sub_neg_eq_add] using hn j hj hv

end Rati.Learning.Tube
