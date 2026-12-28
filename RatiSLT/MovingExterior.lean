/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingInterior

/-! # Discarding alternatives just beyond a moving cutoff

On a fixed shell, a single likelihood test controls the exceptional records.
The threshold is a power of the atom size in concentration units.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K g : W → ℝ} {F : ℕ → Ω → W → ℝ}
  {T R U J : ℕ → ℝ} {l m u v a b c B r d : ℝ}

private theorem weighted_mass {L : ℝ} (hμ : μ S ≠ ⊤) (hA : MeasurableSet A)
    (ha : A ⊆ S) (hL : μ.real A ≤ L) (hB : 0 ≤ B) (hb : ∀ w ∈ A, g w ≤ B) :
    (weightedPrior μ g).real A ≤ B * L := by
  have hi := measure_ne_top_of_subset ha hμ
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi)
    (weightedPrior_le hA hb)).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]
  exact mul_le_mul_of_nonneg_left hL hB

namespace Window

variable (hw : Window l m T R U J)
include hw

theorem shell (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (ha : 1 < a) (hd : 0 < d) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ A ⊆ S, MeasurableSet A → (∀ w ∈ A, K w ∈ Icc (a / J n) (d / J n)) →
      (∫ w in A, density P (relative μ (R n)) S (F n) w ∂weightedPrior μ g) ≤
        E n * laplaceScale (l + r) m (J n) := by
  obtain ⟨b, hb', hba⟩ := exists_between ha
  obtain ⟨k, hk, hkb⟩ := exists_between hb'
  obtain ⟨H, hH, hx⟩ := htest b k (zero_lt_one.trans hk) hkb
  obtain ⟨e, ⟨he, he'⟩, s, hs, hs'⟩ := outer_power (zero_lt_one.trans hb') hba
  obtain ⟨κ, hκ, hm'⟩ := h.powers (1 - e) (e ^ 2) (by linarith) (by positivity)
  obtain ⟨_, _, _, _, _, _, _, _, hex⟩ := h.basic
  obtain ⟨L, hL, hv⟩ := window_bound hm hS hμ hK h₀ d
  have hcut := (tendsto_const_nhds (x := d)).div_atTop hw.narrows
  have hh := ((((tendsto_rpow_neg_atTop hs).comp hw.grows).const_mul L).add
    ((hw.outer_rate hl hk).const_mul H)).const_mul (B * d ^ r)
  rw [mul_zero, mul_zero, add_zero, mul_zero] at hh
  refine ⟨_, hh, ?_⟩
  filter_upwards [hx, hm', hex, hw.basic, hw.clock, hw.narrows.eventually (eventually_ge_atTop 2),
    hcut.eventually (gt_mem_nhds hκ)] with n hx' hm'' hfn hn htn hj hcut'
  obtain ⟨G, hG, hG', hF⟩ := hx'
  obtain ⟨D, hf⟩ := hfn
  obtain ⟨hU, hJ, _, hR⟩ := hn
  have hp := zero_lt_one.trans hU
  have hq := zero_lt_one.trans hJ
  intro A ha' hA hac
  have hlocal (w : W) (hw : w ∈ A) : 0 ≤ g w ∧ g w ≤ B * (d / J n) ^ r :=
    ⟨(hb w (ha' hw)).1, (hb w (ha' hw)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (h₀ w (ha' hw)) (hac w hw).2 hr) hB)⟩
  have hgood (w : W) (hmem : w ∈ A) : (∫ ω in G, F n ω w ∂P) ≤ U n ^ (-s) := by
    obtain ⟨hi, hi'⟩ := hm'' w (ha' hmem) ((hac w hmem).2.trans hcut'.le)
    have h' := hs' _ hU _ ((past_cutoff hU hJ htn).mpr (hac w hmem).1)
    rw [mul_div_cancel₀ _ hp.ne'] at h'
    exact (hf.kept_bound (ha' hmem) (Real.rpow_pos_of_pos hp b) he
      (hF.mono fun _ hω => hω w (ha' hmem)) hi).trans
      ((mul_le_mul_of_nonneg_right hi' (by positivity)).trans h')
  have hvol : μ.real A ≤ L * laplaceScale l m (J n) :=
    (measureReal_mono (fun w hw => show w ∈ S ∩ {w | K w ≤ d / J n} from
      ⟨ha' hw, (hac w hw).2⟩) (measure_ne_top_of_subset inter_subset_left hμ)).trans (hv _ hj)
  have hv' := weighted_mass hμ hA ha' hvol (by positivity) fun w hw => (hlocal w hw).2
  refine (hf.density_region hS (relative_finite _ hμ) hA ha'
    (measure_ne_top_of_subset ha' hν) hG hgood
    (hf.weighted_cap hS hμ hA ha' hR hg (by positivity) hlocal)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hv' (by positivity))
    (mul_le_mul_of_nonneg_right hG' (by positivity))).trans_eq ?_
  have hV := laplaceScale_pos (lam := l) (theta := m) hJ
  simp only [Function.comp_apply, window_factor hq l m r, Real.div_rpow hd.le hq.le,
    Real.rpow_neg hq.le r]
  field_simp

theorem outer (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r) (ha : 1 < a) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (∫ w in S \ {w | K w ≤ a / J n},
        density P (relative μ (R n)) S (F n) w ∂weightedPrior μ g) ≤
        E n * laplaceScale (l + r) m (J n) := by
  obtain ⟨d, hd, E, hE, hfar⟩ := hw.remote h hm hl hS hμ hK h₀ hg hν hB hb hr
  obtain ⟨L, hL, hmid⟩ := hw.shell h htest hm hl hS hμ hK h₀ hg hν hB hb hr ha hd
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h.basic
  have hs := hL.add hE
  rw [add_zero] at hs
  refine ⟨_, hs, ?_⟩
  filter_upwards [hfar, hmid, he] with n hf hm' hn
  obtain ⟨D, hD⟩ := hn
  let A := S \ {w | K w ≤ a / J n}
  let L := {w | K w ≤ d / J n}
  have hA : MeasurableSet A := hS.diff (measurableSet_le hK measurable_const)
  have hL : MeasurableSet L := measurableSet_le hK measurable_const
  have hi := (hD.integrable_density hS (relative_finite (R n) hμ) hν).mono_set
    (show A ⊆ S from sdiff_subset)
  rw [← integral_inter_add_sdiff hL hi, add_mul]
  exact add_le_add
    (hm' (A ∩ L) (inter_subset_left.trans sdiff_subset) (hA.inter hL) fun w hw =>
      ⟨le_of_not_ge hw.1.2, hw.2⟩)
    (hf (A \ L) (sdiff_subset.trans sdiff_subset) (hA.diff hL) fun w hw => lt_of_not_ge hw.2)

end Window
end Rati.SLT.Spike
