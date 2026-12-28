/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeRegular

/-! # Outside the likelihood cutoff

First discard a region beyond a sufficiently large multiple of
log(t)/t. In the remaining shell the sublevel law bounds the volume.
A local cost bound pays for false alarms. Its extra power of K is
what makes the *unweighted* coefficient determine the cutoff.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}
open scoped Topology

variable {g : W → ℝ} {l m u v a b d B r : ℝ}

theorem Experiment.far (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) (ha : A ⊆ S) (hp : 0 < p)
    (hB : 0 ≤ B) (hb : ∀ᵐ ω ∂P, (∫ w in A, kernel μ S (F ω) w ∂ν) ≤ B)
    (hu : ∀ w ∈ A, d - t * (c * K w) ≤ -(p * d)) :
    (∫ w in A, density P μ S F w ∂ν) ≤ (ν.real S + B * M) * Real.exp (-(p * d)) := by
  have hν' : ν.restrict A S ≠ ⊤ := ne_top_of_le_ne_top hν (Measure.restrict_le_self S)
  have hi : ∀ᵐ ω ∂P, cost μ (ν.restrict A) S (F ω) ≤ B := by
    filter_upwards [hb] with ω hω
    unfold kernel at hω
    rwa [cost, Measure.restrict_restrict hS, inter_eq_right.mpr ha, ← integral_div]
  have he := h.upper_cost hS hμ hν' (hS.diff hA) sdiff_subset hB hi hp (d := d)
    (fun w hw hn => hu w (by_contra fun h' => hn ⟨hw, h'⟩))
  rw [h.mean_eq hS hμ hν', Measure.restrict_restrict hS, inter_eq_right.mpr ha,
    measureReal_restrict_apply (hS.diff hA), sdiff_inter_self, measureReal_empty, zero_add] at he
  exact he.trans (mul_le_mul_of_nonneg_right (add_le_add_left
    (ENNReal.toReal_mono hν (Measure.restrict_le_self S)) _) (Real.exp_pos _).le)

theorem scale_gain (v : ℝ) (hu : u < a + r) (hd : 0 < d) :
    Tendsto (fun t : ℝ => t ^ (-a) * cutoff d t ^ r / laplaceScale u v t)
      atTop (𝓝 0) := by
  have he := (power_mul_scale (2 - v + r) hu).const_mul (d ^ r)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hp := zero_lt_one.trans ht
  have hq := Real.log_pos ht
  rw [cutoff, laplaceScale, laplaceScale, Real.div_rpow (by positivity) hp.le,
    Real.mul_rpow hd.le hq.le, show 2 - v + r - 1 = r - (v - 1) by ring,
    Real.rpow_sub hq, Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_neg hp.le,
    Real.rpow_neg hp.le]
  field_simp

section
variable {F : ℕ → Ω → W → ℝ} {T : ℕ → ℝ}

theorem Regular.shell (h : Regular P S K T F)
    (hv : HasLLCExponentsOn (weightedPrior μ g) S K u v)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r)
    (hr : 0 ≤ r) (hl : 0 < l) (hu : u ≤ l + r) (ha : l < a) (hd : 0 < d) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ A ⊆ S, MeasurableSet A → (∀ w ∈ A, K w ∈ Icc (cutoff a (T n)) (cutoff d (T n))) →
        (∫ w in A, density P μ S (F n) w ∂weightedPrior μ g) ≤
          E n * laplaceScale u (v + u) (T n) := by
  obtain ⟨b, hb', hba⟩ := exists_between ha
  obtain ⟨k, hk, hkb⟩ := exists_between hb'
  obtain ⟨H, hH, hx⟩ := h.tests b k (hl.trans hk) hkb
  obtain ⟨e, ⟨he, he'⟩, s, hs, hs'⟩ := outer_power (hl.trans hb') hba
  obtain ⟨κ, hκ, hm⟩ := h.powers (1 - e) (e ^ 2) (by linarith) (by positivity)
  obtain ⟨_, _, _, _, _, _, _, _, hex⟩ := h.basic
  obtain ⟨_, _, L, _, hv'⟩ := volume_bounds hv hd
  have hg' := scale_gain (v + u) (hu.trans_lt (add_lt_add_left hk r)) hd
  have heq := (((tendsto_rpow_neg_atTop hs).comp h.grows).const_mul L).add
    ((hg'.comp h.grows).const_mul (H * B))
  rw [mul_zero, mul_zero, add_zero] at heq
  refine ⟨_, heq, ?_⟩
  filter_upwards [hx, hm, hex, h.grows.eventually hv',
    h.grows.eventually (eventually_gt_atTop 1),
    h.grows.eventually ((cutoff_tendsto hd).eventually (Ioo_mem_nhdsGT hκ))]
    with n htest hmn hfn hvn ht hcut
  obtain ⟨G, hG, hG', hF⟩ := htest
  obtain ⟨D, hf⟩ := hfn
  intro A ha' hA hac
  have ht' := zero_lt_one.trans ht
  have hc : 0 < cutoff d (T n) := hcut.1
  have hlocal (w : W) (hw : w ∈ A) : 0 ≤ g w ∧ g w ≤ B * cutoff d (T n) ^ r :=
    ⟨(hb w (ha' hw)).1, (hb w (ha' hw)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (h₀ w (ha' hw)) (hac w hw).2 hr) hB)⟩
  have hν := weightedPrior_finite hA (measure_ne_top_of_subset ha' hμ) fun w hw =>
    (hlocal w hw).2
  have hgood (w : W) (hw : w ∈ A) : (∫ ω in G, F n ω w ∂P) ≤ T n ^ (-s) := by
    obtain ⟨hi, hi'⟩ := hmn w (ha' hw) ((hac w hw).2.trans hcut.2.le)
    exact (hf.kept_bound (ha' hw) (Real.rpow_pos_of_pos ht' b) he
      (hF.mono fun _ hω => hω w (ha' hw)) hi).trans
      ((mul_le_mul_of_nonneg_right hi' (by positivity)).trans
        (hs' _ ht _ (hac w hw).1))
  have hl' : (weightedPrior μ g).real A ≤ L * laplaceScale u (v + u) (T n) :=
    (measureReal_mono (fun w hw => show w ∈ S ∩ {w | K w ≤ cutoff d (T n)} from
      ⟨ha' hw, (hac w hw).2⟩) (weightedPrior_finite
        (hS.inter (measurableSet_le hK measurable_const))
        (measure_ne_top_of_subset inter_subset_left hμ) fun w hw =>
          (hb w hw.1).2.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (h₀ w hw.1) hw.2 hr) hB))).trans hvn.2
  refine (hf.density_region hS hμ hA ha' hν hG hgood
    (hf.kernel_region hS hμ hA ha' hg (by positivity) hlocal)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hl' (by positivity))
    (mul_le_mul_of_nonneg_right hG' (by positivity))).trans_eq ?_
  have hp : 0 < laplaceScale u (v + u) (T n) := laplaceScale_pos ht
  simp only [Function.comp_apply]
  field_simp

end

end Rati.SLT.Spike
