/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LorenzStability
import Rati.Learning.MixedLorenz

/-! # When does approximate optimality determine a rule?

For a moving mixture, the disagreement with the cutoff is weighted
by the remaining fraction of the second report. This is an equivalence
even for sequences oscillating between informative and flat curves.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g r Z U : ι → Ω → ℝ} {p q ε : ℝ} {z B : ι → ℝ}

theorem PowerLorenz.mono {M : Filter ι} (h : PowerLorenz P L f g Z p q) (hm : M ≤ L) :
    PowerLorenz P M f g Z p q :=
  ⟨h.order.filter_mono hm,
    ⟨h.first.pos, h.first.valid.filter_mono hm,
      fun x hx => (h.first.interior x hx).mono_left hm⟩,
    ⟨h.second.pos, h.second.valid.filter_mono hm,
      fun x hx => (h.second.interior x hx).mono_left hm⟩⟩

theorem scaled_zero_iff {w v : ι → ℝ} (hw : ∀ᶠ i in L, w i ∈ Icc (0 : ℝ) 1)
    (hv : ∀ᶠ i in L, |v i| ≤ 1) :
    Tendsto (fun i => w i * v i) L (𝓝 0) ↔
      ∀ δ : ℝ, 0 < δ → Tendsto v (L ⊓ 𝓟 {i | δ ≤ w i}) (𝓝 0) := by
  constructor
  · intro h δ hd
    refine Metric.tendsto_nhds.mpr fun ε he => eventually_inf_principal.mpr ?_
    filter_upwards [Metric.tendsto_nhds.mp h _ (mul_pos hd he)] with i hi (hi' : δ ≤ w i)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (hd.trans_le hi')] at hi
    rw [Real.dist_eq, sub_zero]
    exact (mul_lt_mul_iff_right₀ hd).mp
      ((mul_le_mul_of_nonneg_right hi' (abs_nonneg _)).trans_lt hi)
  intro h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hh := eventually_inf_principal.mp (Metric.tendsto_nhds.mp (h ε he) _ he)
  filter_upwards [hw, hv, hh] with i hi hj hk
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hi.1]
  rcases lt_or_ge (w i) ε with hl | hl
  · exact (mul_le_of_le_one_right hi.1 hj).trans_lt hl
  have ht := hk hl
  rw [Real.dist_eq, sub_zero] at ht
  exact (mul_le_of_le_one_left (abs_nonneg _) hi.2).trans_lt ht

namespace MixedLorenz

variable (h : MixedLorenz P L f g r Z p q z)
  (hb : ∀ᶠ i in L, B i ∈ Icc (0 : ℝ) 1)
  (hu : ∀ᶠ i in L, Retention (U i))
  (hf : Tendsto (fun i => weightedMean P (U i) (f i) - B i) L (𝓝 0))

include h hu hf

theorem excess :
    Tendsto (fun i =>
      (weightedMean P (U i) (r i) - mixedPower (q / p) (z i) (B i)) -
      (1 - z i) * (weightedMean P (U i) (g i) - B i ^ (q / p))) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.link (half_pos he), h.share, hu, Metric.tendsto_nhds.mp hf _ (half_pos he)]
    with i hi hz hU hh
  rw [Real.dist_eq, sub_zero] at hh ⊢
  have hj : |z i * (weightedMean P (U i) (f i) - B i)| < ε / 2 := by
    rw [abs_mul, abs_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz.2.le).trans_lt hh
  have he' := (abs_add_le _ _).trans_lt ((add_lt_add (hi _ hU) hj).trans_eq (add_halves _))
  convert he' using 2
  unfold mixedPower
  ring

include hb in
theorem optimal_iff (hpq : p < q) :
    Tendsto (fun i => weightedMean P (U i) (r i) - mixedPower (q / p) (z i) (B i))
      L (𝓝 0) ↔
    Tendsto (fun i => (1 - z i) *
      weightedMean P (fun ω => |U i ω - belowScore (Z i) (B i ^ p⁻¹) ω|) (f i)) L (𝓝 0) := by
  have hw : ∀ᶠ i in L, 1 - z i ∈ Icc (0 : ℝ) 1 :=
    h.share.mono fun _ hi => ⟨sub_nonneg.mpr hi.2.le, sub_le_self _ hi.1⟩
  have hg : ∀ᶠ i in L, |weightedMean P (U i) (g i) - B i ^ (q / p)| ≤ 1 := by
    filter_upwards [h.source.order, hb, hu] with i hi hx hU
    have ha := hi.second.mem hU
    have hl := Real.rpow_nonneg hx.1 (q / p)
    have hh := Real.rpow_le_one hx.1 hx.2 (div_pos h.source.second.pos h.source.first.pos).le
    exact abs_le.mpr ⟨by linarith only [ha.1, hh], by linarith only [ha.2, hl]⟩
  have hd : ∀ᶠ i in L,
      |weightedMean P (fun ω => |U i ω - belowScore (Z i) (B i ^ p⁻¹) ω|) (f i)| ≤ 1 := by
    filter_upwards [h.source.order, hu] with i hi hU
    have ha := hi.first.mem (hU.diff (Retention.below hi.measurable (B i ^ p⁻¹)))
    exact (abs_of_nonneg ha.1).trans_le ha.2
  have he := h.excess hu hf
  refine Iff.trans (b := Tendsto (fun i => (1 - z i) *
    (weightedMean P (U i) (g i) - B i ^ (q / p))) L (𝓝 0)) ?_ ?_
  · constructor
    · intro ht
      simpa only [sub_zero, sub_sub_cancel] using ht.sub he
    intro ht
    simpa only [add_zero, sub_add_cancel] using he.add ht
  rw [scaled_zero_iff hw hg, scaled_zero_iff hw hd]
  refine forall_congr' fun δ => forall_congr' fun _ => ?_
  have hm : L ⊓ 𝓟 {i | δ ≤ 1 - z i} ≤ L := inf_le_left
  rw [← (h.source.mono hm).optimal_iff hpq (hb.filter_mono hm) (hu.filter_mono hm),
    and_iff_right (hf.mono_left hm)]

end MixedLorenz
end Rati.Learning
