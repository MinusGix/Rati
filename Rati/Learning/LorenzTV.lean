/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ReportTV
import Rati.Learning.MixedStability

/-! # The largest separation between two report-weighted laws

For powers p < q, set k = q/p. The maximum of b - b^k is attained at
b = (1/k)^(1/(k-1)). A score threshold attaining this first share
asymptotically realizes the full total variation distance.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g r Z U : ι → Ω → ℝ} {p q ε : ℝ} {z B : ι → ℝ}

def separatingShare (k : ℝ) := k⁻¹ ^ (k - 1)⁻¹

def powerTV (k : ℝ) := separatingShare k - separatingShare k ^ k

section

variable {k b : ℝ} (hk : 1 < k)
include hk

theorem separatingShare_mem : separatingShare k ∈ Ioo (0 : ℝ) 1 := by
  have hi := inv_pos.mpr (zero_lt_one.trans hk)
  exact ⟨Real.rpow_pos_of_pos hi _, Real.rpow_lt_one hi.le
    (inv_lt_one_of_one_lt₀ hk) (inv_pos.mpr (sub_pos.mpr hk))⟩

theorem separatingShare_eq : k * separatingShare k ^ k = separatingShare k := by
  have hp := zero_lt_one.trans hk
  have hh : separatingShare k ^ (k - 1) = k⁻¹ :=
    Real.rpow_inv_rpow (inv_pos.mpr hp).le (sub_pos.mpr hk).ne'
  rw [Real.rpow_sub_one (separatingShare_mem hk).1.ne'] at hh
  rw [(div_eq_iff (separatingShare_mem hk).1.ne').mp hh, mul_inv_cancel_left₀ hp.ne']

theorem powerTV_pos : 0 < powerTV k := by
  obtain ⟨hl, hh⟩ := separatingShare_mem hk
  exact sub_pos.mpr (Real.rpow_lt_self_of_lt_one hl hh hk)

theorem powerTV_max (hb : 0 ≤ b) : b - b ^ k ≤ powerTV k := by
  have hp := (separatingShare_mem hk).1
  have hq := Real.rpow_pos_of_pos hp k
  have hh := one_add_mul_self_le_rpow_one_add (show -1 ≤ b / separatingShare k - 1 by
    linarith only [div_nonneg hb hp.le]) hk.le
  rw [add_sub_cancel, Real.div_rpow hb hp.le, le_div_iff₀ hq] at hh
  have he : k * (b / separatingShare k) * separatingShare k ^ k = b := by
    rw [mul_right_comm, separatingShare_eq hk, mul_div_cancel₀ _ hp.ne']
  unfold powerTV
  linarith only [hh, he, separatingShare_eq hk]

end

namespace PowerLorenz
variable (h : PowerLorenz P L f g Z p q) (hpq : p < q)
include h hpq

theorem separation :
    Tendsto (fun i =>
      let u := belowScore (Z i) (separatingShare (q / p) ^ p⁻¹)
      weightedMean P u (f i) - weightedMean P u (g i)) L (𝓝 (powerTV (q / p))) := by
  have hk := (one_lt_div h.first.pos).mpr hpq
  obtain ⟨hf, hg⟩ := h.threshold (B := fun _ => separatingShare (q / p))
    (Eventually.of_forall fun _ => Ioo_subset_Icc_self (separatingShare_mem hk))
  have hm := hf.sub hg
  rw [sub_zero] at hm
  have ht := hm.add_const (powerTV (q / p))
  rw [zero_add] at ht
  refine ht.congr (fun i => ?_)
  unfold powerTV
  ring

theorem tv :
    Tendsto (fun i => reportTV P (f i) (g i)) L (𝓝 (powerTV (q / p))) := by
  have hk := (one_lt_div h.first.pos).mpr hpq
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.order, h.lower (half_pos he),
    Metric.tendsto_nhds.mp (h.separation hpq) ε he] with i ho hi hl
  rw [Real.dist_eq, abs_lt] at hl ⊢
  constructor
  · exact hl.1.trans_le (sub_le_sub (ho.first.le_tv ho.second
      (Retention.below ho.measurable _)) le_rfl)
  obtain ⟨G, hm, hg⟩ := ho.first.attain_tv ho.second
  rw [massShare_eq _ _ hm, massShare_eq _ _ hm] at hg
  have hu := Retention.event hm
  linarith only [powerTV_max hk (ho.first.mem hu).1, hg, hi _ hu, he]

end PowerLorenz
namespace MixedLorenz

private theorem bound_change {ε x y a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hx : |x - a * y| < ε / 2) {c : ℝ} (hy : |y - c| < ε / 2) : |x - a * c| < ε := by
  have hh : |a * y - a * c| < ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt hy
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hx hh).trans_eq (add_halves _))

theorem tv (h : MixedLorenz P L f g r Z p q z) (hpq : p < q)
    (hr : ∀ᶠ i in L, SamplingWeight P (r i)) :
    Tendsto (fun i => reportTV P (f i) (r i) - (1 - z i) * powerTV (q / p)) L (𝓝 0) ∧
    Tendsto (fun i => reportTV P (r i) (g i) - z i * powerTV (q / p)) L (𝓝 0) := by
  have hl (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in L, |reportTV P (f i) (r i) - (1 - z i) * powerTV (q / p)| < ε ∧
        |reportTV P (r i) (g i) - z i * powerTV (q / p)| < ε := by
    filter_upwards [h.source.order, h.share, hr, h.link (half_pos he),
      Metric.tendsto_nhds.mp (h.source.tv hpq) _ (half_pos he)] with i ho hz hr' hi hv
    rw [Real.dist_eq] at hv
    have hw := sub_nonneg.mpr hz.2.le
    constructor
    · refine bound_change ⟨hw, sub_le_self _ hz.1⟩
        (ho.first.tv_compare hr' ho.first ho.second hw ?_) hv
      intro U hU
      rw [abs_sub_comm]
      convert hi _ hU using 2
      ring
    refine bound_change ⟨hz.1, hz.2.le⟩
      (hr'.tv_compare ho.second ho.first ho.second hz.1 ?_) hv
    intro U hU
    convert hi _ hU using 2
    ring
  constructor
  · exact Metric.tendsto_nhds.mpr fun ε he => (hl ε he).mono fun i hi =>
      by simpa only [Real.dist_eq, sub_zero] using hi.1
  exact Metric.tendsto_nhds.mpr fun ε he => (hl ε he).mono fun i hi =>
    by simpa only [Real.dist_eq, sub_zero] using hi.2

end MixedLorenz

end Rati.Learning
