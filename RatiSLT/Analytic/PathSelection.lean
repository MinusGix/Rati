/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.CovarianceBall
import RatiSLT.Phase.Margins
import RatiSLT.Phase.GibbsFamily

/-!
# Pathwise selection on the iterated-logarithm scale

Center every empirical free energy by the *same* reference fit,
then keep the full local penalty at the effective sample size. After
this centering the empirical energies move jointly in a covariance
ellipsoid. The directions are determined by reference contrasts alone.
No absolute integrability of the individual reference log likelihoods
is required.

The statement covers arbitrary adaptive temperatures and moving prior
shifts. In particular, the unscaled comparison produces an
exact cluster set of the posterior, including the Laplace amplitudes.
At a diverging comparison scale the same ellipsoid decides strict
dominance and tests for recurrent switches.
-/

noncomputable section

namespace Rati.SLT.Phase.Stream.LIL

open Filter Topology Real Function

/-- w is the multiplier applied to the energies. Typical choices are
one, the inverse logarithm of effective size and its iterated analogue. -/
structure Scale (b w : ℕ → ℝ) (c a : ℝ) : Prop where
  effective : Tendsto (fun n : ℕ => n * b n) atTop atTop
  weight : Tendsto w atTop (𝓝 c)
  signal : Tendsto (fun n => w n * b n * radius n) atTop (𝓝 a)

variable {b w : ℕ → ℝ} {c a : ℝ}

theorem Scale.positive (h : Scale b w c a) : ∀ᶠ n in atTop, 0 < b n :=
  (h.effective.eventually_gt_atTop 0).mono fun _ hx =>
    pos_of_mul_pos_right hx (Nat.cast_nonneg _)

theorem Scale.slack (h : Scale b w c a) :
    Tendsto (fun n => w n * b n * time n) atTop (𝓝 0) := by
  have ht := h.signal.mul (rate_zero.div_const 2)
  rw [zero_div, mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [time_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hp
  have hs : radius n ^ 2 = 2 * time n * n := sq_sqrt (by positivity)
  change _ * (rate n / 2) = _
  rw [rate]
  field_simp
  linear_combination w n * b n * hs

theorem Scale.cooled (h : Scale b w c a) (hc : c ≠ 0) :
    Tendsto (fun n => b n * time n) atTop (𝓝 0) := by
  have ht := h.slack.div h.weight hc
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [h.weight.eventually_ne hc] with n hn
  rw [Pi.div_apply]
  field_simp

theorem Scale.fixed (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    (ha : Tendsto (fun n => b n * radius n) atTop (𝓝 a)) :
    Scale b (fun _ => 1) 1 a :=
  ⟨ht, tendsto_const_nhds, by simpa only [one_mul] using ha⟩

end Rati.SLT.Phase.Stream.LIL

namespace Rati.SLT.Phase.Basin

open Filter MeasureTheory ProbabilityTheory Real Set SingularLearningTheory Function Topology
open Rati.SLT.Phase.Stream.LIL

variable {X I Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {q : Measure X}
  [IsProbabilityMeasure q] {P : Measure Ω} {Xs : ℕ → Ω → X} {ω : Ω}
  {b w : ℕ → ℝ} {c a : ℝ} (B C : Basin q)

/-- A positive mean favors B. When both losses exist this is
exactly C.loss - B.loss. -/
def meanContrast := ∫ x, B.contrast C x ∂q

def refScore (x : X) := B.contrast C x - B.meanContrast C

/-- The local free-energy center after subtracting the extensive
empirical reference fit of C. -/
def anchoredCost (t : ℝ) :=
  -(t * B.meanContrast C) - log (laplaceScale B.lam B.m t) - log B.amplitude

theorem anchoredCost_eq (hB : Integrable B.reference q) (hC : Integrable C.reference q)
    {t : ℝ} (ht : 1 < t) :
    B.anchoredCost C t = (B.profile 1).realScore t - t * C.loss - log B.amplitude := by
  rw [anchoredCost, meanContrast, B.contrast_mean C hB hC, B.log_scale ht]
  ring

theorem refScore_score (h : MemLp (B.contrast C) 2 q) : Score q (B.refScore C) := by
  refine ⟨(B.measurable_reference.sub C.measurable_reference).sub measurable_const,
    h.sub (memLp_const _), ?_⟩
  unfold refScore
  rw [integral_sub (h.integrable (by norm_num)) (integrable_const _)]
  simp [meanContrast]

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem refScore_sum (Xs : ℕ → Ω → X) (ω : Ω) (n : ℕ) :
    total (B.refScore C) n (fun i => Xs i ω) =
      n * C.fit Xs (n, ω) - n * B.fit Xs (n, ω) - n * B.meanContrast C := by
  simp only [total, refScore, Finset.sum_sub_distrib, B.contrast_sum C,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- One stream event controls the local analytic error for every
admissible adaptive comparison. -/
def PathAccuracy (Xs : ℕ → Ω → X) (ω : Ω) :=
  ∀ (b w : ℕ → ℝ) (c a : ℝ), Scale b w c a →
    Tendsto (fun n => w n * (B.energy (b n) Xs (n, ω) -
      B.approximation (b n) (n * b n) Xs (n, ω) + log B.amplitude)) atTop (𝓝 0)

theorem path_accuracy (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, B.PathAccuracy Xs ω := by
  obtain ⟨C,T,K,_,he⟩ := B.error_lil hiid
  filter_upwards [he, B.tempering_path hiid] with ω hw ht b w c a h
  by_cases hc : c = 0
  swap
  · have hu := ht (fun x => b x.1) (h.cooled hc) h.effective
    have hl := h.weight.mul ((tendsto_map'_iff.mp hu.energy_limit).add_const (log B.amplitude))
    simpa only [neg_add_cancel, mul_zero, comp_apply] using hl
  subst c
  have hu := (h.weight.abs.mul_const (C + |log B.amplitude|)).add
    ((h.slack.abs.const_mul K).div_const 2)
  simp only [abs_zero, zero_mul, mul_zero, zero_div, add_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hw, h.effective.eventually_ge_atTop T, h.positive,
    time_top.eventually_gt_atTop 0] with n hn he hp ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
    (hn _ hp he) le_rfl)) (abs_nonneg (w n))).trans_eq ?_
  unfold time
  ring

variable [Fintype I] (D : I → Basin q)

/-- Normalized centered reference contrasts on one data stream. -/
def directionsAt (Xs : ℕ → Ω → X) (ω : Ω) :=
  vector (fun i => (D i).refScore C) (fun i => Xs i ω)

def refEllipsoid := ellipsoid q (fun i => (D i).refScore C)

/-- All conclusions below use exactly this full-measure event. -/
structure SampleLaw (Xs : ℕ → Ω → X) (ω : Ω) : Prop where
  analytic : ∀ i, (D i).PathAccuracy Xs ω
  trace : CompactTrace (directionsAt C D Xs ω) (refEllipsoid C D)

theorem sample_law (hiid : IsIIDSample q Xs P) (h : ∀ i, MemLp ((D i).contrast C) 2 q) :
    ∀ᵐ ω ∂P, SampleLaw C D Xs ω := by
  filter_upwards [ae_all_iff.mpr fun i => (D i).path_accuracy hiid,
    iid_trace hiid (fun i => (D i).refScore_score C (h i))] with ω ha ht
  exact ⟨ha, ht⟩

/-- An arbitrary shift v per basin (negative log prior multiplier).
The baseline r is shared across the competition. -/
def scaledEnergy (Xs : ℕ → Ω → X) (ω : Ω) (b w r : ℕ → ℝ) (v : ℕ → I → ℝ)
    (n : ℕ) (i : I) :=
  w n * ((D i).energy (b n) Xs (n, ω) + v n i - b n * (n * C.fit Xs (n, ω)) - r n)

def scaledCenter (b w r : ℕ → ℝ) (v : ℕ → I → ℝ) (n : ℕ) (i : I) :=
  w n * ((D i).anchoredCost C (n * b n) + v n i - r n)

omit [MeasurableSpace Ω]

/-- Negative log weights before posterior normalization. -/
def chargedEnergy (Xs : ℕ → Ω → X) (ω : Ω) (b : ℕ → ℝ) (v : ℕ → I → ℝ)
    (n : ℕ) (i : I) := (D i).energy (b n) Xs (n, ω) + v n i

/-- The anchor cancels. Even with an arbitrary number of competitors
or duplicated labels, a projected excursion fills the whole interval. -/
theorem ref_projection (h : ∀ i, MemLp ((D i).contrast C) 2 q) (j i : I) {s : ℝ} :
    (∃ z ∈ refEllipsoid C D, z j - z i = s) ↔ |s| ≤ √Var[(D j).contrast (D i); q] := by
  classical
  let f k := (D k).refScore C
  let u : I → ℝ := fun k => (if k = j then 1 else 0) - (if k = i then 1 else 0)
  have hf (k) : Score q (f k) := (D k).refScore_score C (h k)
  have hu (y : I → ℝ) : ∑ k, u k * y k = y j - y i := by
    simp [u, sub_mul, Finset.sum_sub_distrib]
  have he : combination f u = f j - f i := funext fun x => hu (fun k => f k x)
  have hp := project (r := s) hf u
  simp_rw [hu, he, ← ((hf j).sub (hf i)).variance] at hp
  have hdiff : f j - f i = fun x => (D j).contrast (D i) x -
      ((D j).meanContrast C - (D i).meanContrast C) := by
    ext x
    simp only [f, refScore, contrast, Pi.sub_apply]
    ring
  rw [hdiff, variance_sub_const (X := (D j).contrast (D i)) (μ := q)
    ((D j).measurable_reference.sub (D i).measurable_reference).aestronglyMeasurable] at hp
  exact hp

/-- The full range of stochastic offsets in a pairwise comparison.
Absolute value permits either orientation of the projection. -/
theorem ref_interval (h : ∀ i, MemLp ((D i).contrast C) 2 q) (j i : I) {s : ℝ} :
    (∃ z ∈ refEllipsoid C D, a * (z j - z i) = s) ↔
      |s| ≤ |a| * √Var[(D j).contrast (D i); q] := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((ref_projection C D h j i).mp ⟨z, hz, rfl⟩) (abs_nonneg _)
  intro hs
  by_cases ha : a = 0
  · obtain ⟨z, hz, _⟩ := (ref_projection C D h j i (s := 0)).mpr (by rw [abs_zero]; positivity)
    simp only [ha, abs_zero, zero_mul, abs_nonpos_iff] at hs
    exact ⟨z, hz, by rw [ha, zero_mul, hs]⟩
  have hd : |s/a| ≤ √Var[(D j).contrast (D i); q] := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr ha), mul_comm]
    exact hs
  obtain ⟨z, hz, he⟩ := (ref_projection C D h j i).mpr hd
  exact ⟨z, hz, by rw [he, mul_div_cancel₀ _ ha]⟩

omit [IsProbabilityMeasure q] [Fintype I] in
theorem chargedEnergy_add (Xs : ℕ → Ω → X) (ω : Ω) (b : ℕ → ℝ) (v V : ℕ → I → ℝ) :
    chargedEnergy D Xs ω b (v+V) = chargedEnergy D Xs ω b v + V := by
  ext n i
  simp only [chargedEnergy, Pi.add_apply, add_assoc]

namespace SampleLaw

variable {C D} {φ : ℕ → ℕ} {z : I → ℝ} {r : ℕ → ℝ} {v : ℕ → I → ℝ}
  (H : SampleLaw C D Xs ω)

include H

/-- The shared direction z supplies all stochastic corrections, even
after an adaptive choice of b, w, shifts and centering. -/
theorem track (h : Scale b w c a) (r : ℕ → ℝ) (v : ℕ → I → ℝ)
    (hφ : StrictMono φ) (hz : Tendsto (directionsAt C D Xs ω ∘ φ) atTop (𝓝 z)) (i : I) :
    Tendsto (fun k => scaledEnergy C D Xs ω b w r v (φ k) i -
      scaledCenter C D b w r v (φ k) i) atTop (𝓝 (-(a * z i))) := by
  have ht := ((H.analytic i b w c a h).comp hφ.tendsto_atTop).sub
    ((h.signal.comp hφ.tendsto_atTop).mul (tendsto_pi_nhds.mp hz i))
  rw [zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop 0,
    (time_top.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with k hn hl
  simp only [comp_apply, scaledEnergy, scaledCenter, directionsAt, vector, reading,
    refScore_sum, anchoredCost, approximation]
  have hp := radius_pos hn hl
  rw [mul_assoc (w _ * b _) (radius _), mul_div_cancel₀ _ hp.ne']
  ring

theorem scaled_trace (h : Scale b w c a) {d : I → ℝ}
    (hd : Tendsto (scaledCenter C D b w r v) atTop (𝓝 d)) :
    CompactTrace (scaledEnergy C D Xs ω b w r v)
      ((fun (z : I → ℝ) i => d i - a * z i) '' refEllipsoid C D) := by
  refine H.trace.image fun z _ φ hφ hz => tendsto_pi_nhds.mpr fun i => ?_
  have ht := (H.track h r v hφ hz i).add ((tendsto_pi_nhds.mp hd i).comp hφ.tendsto_atTop)
  simpa only [comp_apply, sub_add_cancel, neg_add_eq_sub] using ht

variable [Nonempty I]

/-- Scaled odds relative to any pair. The reference in the centering
can be different from both members of the pair. -/
theorem log_ratio (h : Scale b w c a) (r : ℕ → ℝ) (v : ℕ → I → ℝ)
    (hφ : StrictMono φ) (hz : Tendsto (directionsAt C D Xs ω ∘ φ) atTop (𝓝 z)) (i j : I) :
    Tendsto (fun k => w (φ k) * log (posterior (chargedEnergy D Xs ω b v (φ k)) i /
      posterior (chargedEnergy D Xs ω b v (φ k)) j) -
        (scaledCenter C D b w r v (φ k) j - scaledCenter C D b w r v (φ k) i))
      atTop (𝓝 (a * (z i - z j))) := by
  have ht := (H.track h r v hφ hz j).sub (H.track h r v hφ hz i)
  rw [show -(a * z j) - -(a * z i) = a * (z i - z j) by ring] at ht
  exact ht.congr fun k => by
    rw [log_odds]
    unfold scaledEnergy chargedEnergy
    ring

/-- At order one the posterior has an exact compact cluster set on
each surviving face. Every direction on the ellipsoid occurs, even
with repeated or redundant reference predictions. -/
theorem posterior_trace {S : Set I} (hs : S.Nonempty) {d : I → ℝ}
    (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    (ha : Tendsto (fun n => b n * radius n) atTop (𝓝 a))
    (hin : ∀ i ∈ S,
      Tendsto (fun n => scaledCenter C D b (fun _ => 1) r v n i) atTop (𝓝 (d i)))
    (hout : ∀ i ∉ S,
      Tendsto (fun n => scaledCenter C D b (fun _ => 1) r v n i) atTop atTop) :
    CompactTrace (fun n => (posterior (chargedEnergy D Xs ω b v n)).prob)
      ((fun z : I → ℝ => Gibbs.law S (fun i => a * z i - d i)) '' refEllipsoid C D) := by
  refine H.trace.image fun z _ φ hφ hz => ?_
  let E k := chargedEnergy D Xs ω b v (φ k)
  let g i := a * z i - d i
  let R k := b (φ k) * (φ k * C.fit Xs (φ k, ω)) + r (φ k)
  let U k i := scaledCenter C D b (fun _ => 1) r v (φ k) i
  have he (i : I) :
      Tendsto (fun k => E k i - R k - U k i) atTop (𝓝 (-(a * z i))) :=
    (H.track (Scale.fixed ht ha) r v hφ hz i).congr fun k => by
      unfold E R U scaledEnergy chargedEnergy
      ring
  have hu (i) (hi : i ∈ S) :
      Tendsto (fun k => E k i - R k + g i) atTop (𝓝 0) := by
    have hd : Tendsto (fun k => U k i) atTop (𝓝 (d i)) := (hin i hi).comp hφ.tendsto_atTop
    have hc := ((he i).add hd).add_const (g i)
    rw [show -(a*z i) + d i + g i = 0 by unfold g; ring] at hc
    simpa only [sub_add_cancel] using hc
  have h₀ : Tendsto (fun k => (posterior (E k)).prob - Gibbs.law S g)
      atTop (𝓝 0) := by
    apply Gibbs.posterior_tracks (v := fun _ => g) hs
    · intro i hi
      obtain ⟨j, hj⟩ := hs
      refine ⟨j, ?_⟩
      have hI : Tendsto (fun k => U k i) atTop atTop := (hout i hi).comp hφ.tendsto_atTop
      refine ((hI.atTop_add (he i)).atTop_add (((hu j hj).sub_const (g j)).neg)).congr ?_
      intro k
      ring
    intro i hi j hj
    have h := (hu i hi).sub (hu j hj)
    rw [sub_zero] at h
    exact h.congr fun k => by ring
  have h₁ := h₀.add_const (Gibbs.law S g)
  simp only [sub_add_cancel, zero_add] at h₁
  exact h₁

omit [Nonempty I] in
/-- The scaled gap of j relative to i has a positive limit or goes to
infinity. In either case j is excluded along the subsequence. -/
theorem gap_at {i j : I} (h : Scale b w 0 a) (hp : ∀ᶠ n in atTop, 0 < w n)
    (hφ : StrictMono φ) (hz : Tendsto (directionsAt C D Xs ω ∘ φ) atTop (𝓝 z))
    (hd : ∃ u, a * (z j - z i) < u ∧ ∀ᶠ n in atTop,
      u ≤ scaledCenter C D b w r v n j - scaledCenter C D b w r v n i) :
    Tendsto (fun k => chargedEnergy D Xs ω b v (φ k) j - chargedEnergy D Xs ω b v (φ k) i)
      atTop atTop := by
  obtain ⟨u, hu, he⟩ := hd
  have hl := ((H.track h r v hφ hz j).sub (H.track h r v hφ hz i)).add_const u
  have hn : 0 < -(a*z j) - -(a*z i) + u := by linarith
  have hw : Tendsto (fun k => (w (φ k))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h.weight.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually hp⟩)
  refine tendsto_atTop_mono' atTop ?_ (hw.atTop_mul_pos hn hl)
  filter_upwards [hφ.tendsto_atTop.eventually he, hφ.tendsto_atTop.eventually hp]
    with k hk hpos
  rw [inv_mul_le_iff₀ hpos]
  unfold scaledEnergy chargedEnergy
  linarith only [hk]

/-- If i is a strict winner in a direction in the covariance ellipsoid
then the posterior on i approaches one along a subsequence. -/
theorem recurrent_winner (i : I) (h : Scale b w 0 a) (hp : ∀ᶠ n in atTop, 0 < w n)
    (hz : z ∈ refEllipsoid C D)
    (hd : ∀ j, j ≠ i → ∃ u, a * (z j - z i) < u ∧ ∀ᶠ n in atTop,
      u ≤ scaledCenter C D b w r v n j - scaledCenter C D b w r v n i) :
    MapClusterPt 1 atTop (fun n => posterior (chargedEnergy D Xs ω b v n) i) := by
  obtain ⟨φ, hφ, ht⟩ := H.trace.reach z hz
  apply MapClusterPt.of_comp hφ.tendsto_atTop
  exact ((posterior_tendsto_one_iff (chargedEnergy D Xs ω b v ∘ φ) i).mpr
    (fun _ hj => H.gap_at h hp hφ ht (hd _ hj))).mapClusterPt

/-- Uniform strict victory across all directions gives full convergence. -/
theorem permanent_winner (i : I) (h : Scale b w 0 a) (hp : ∀ᶠ n in atTop, 0 < w n)
    (hd : ∀ z ∈ refEllipsoid C D, ∀ j, j ≠ i → ∃ u, a * (z j - z i) < u ∧ ∀ᶠ n in atTop,
      u ≤ scaledCenter C D b w r v n j - scaledCenter C D b w r v n i) :
    Tendsto (fun n => posterior (chargedEnergy D Xs ω b v n) i) atTop (𝓝 1) := by
  refine (posterior_tendsto_one_iff _ _).mpr fun j hj => tendsto_atTop.mpr fun t =>
    H.trace.eventually ?_
  exact fun z hz φ hφ ht => (H.gap_at h hp hφ ht (hd z hz j hj)).eventually_ge_atTop t

open Rati.Learning Robustness

/-- Exact interval of scaled, centered log odds under fixed or adaptive
temperature and charges. Includes L² contrasts with zero variance. -/
theorem ratio_trace (h : Scale b w c a) (h₂ : ∀ i, MemLp ((D i).contrast C) 2 q)
    (r : ℕ → ℝ) (v : ℕ → I → ℝ) (i j : I) :
    CompactTrace (fun n => w n * log (posterior (chargedEnergy D Xs ω b v n) i /
      posterior (chargedEnergy D Xs ω b v n) j) -
        (scaledCenter C D b w r v n j - scaledCenter C D b w r v n i))
      {s | |s| ≤ |a| * √Var[(D i).contrast (D j); q]} := by
  have he : {s | |s| ≤ |a| * √Var[(D i).contrast (D j); q]} =
      (fun z : I → ℝ => a * (z i - z j)) '' refEllipsoid C D := by
    ext s
    exact (ref_interval C D h₂ i j).symm
  rw [he]
  exact H.trace.image fun _ _ _ hφ hz => H.log_ratio h r v hφ hz i j

variable {d : I → ℝ} (h : Scale b w 0 a) (hp : ∀ᶠ n in atTop, 0 < w n)
  (hd : Tendsto (scaledCenter C D b w r v) atTop (𝓝 d))

include h hd

omit [Nonempty I] in
theorem centered :
    CompactTrace (scaled (chargedEnergy D Xs ω b v) w
      (fun n => b n * (n * C.fit Xs (n, ω)) + r n))
      ((fun (z : I → ℝ) i => d i - a * z i) '' refEllipsoid C D) := by
  have he : scaled (chargedEnergy D Xs ω b v) w
      (fun n => b n * (n * C.fit Xs (n, ω)) + r n) = scaledEnergy C D Xs ω b w r v := by
    ext n i
    simp only [scaled, scaledEnergy, chargedEnergy, sub_add_eq_sub_sub]
  rw [he]
  exact H.scaled_trace h hd

include hp

/-- All recurrent mixtures allowed by subleading changes of negative
log prior, on the same sample path and at the same temperatures. -/
theorem attainable (p : ProbDist I ℝ) :
    (∃ V : ℕ → I → ℝ, Small w V ∧
      MapClusterPt p.prob atTop (fun n => (posterior (chargedEnergy D Xs ω b (v+V) n)).prob)) ↔
      ∃ z ∈ refEllipsoid C D, Supported p (fun i => d i - a * z i) := by
  simp_rw [chargedEnergy_add]
  rw [reachable_iff h.weight hp (H.centered h hd)]
  exact exists_mem_image

/-- A strict margin against the full LIL radius is necessary as well
as sufficient for stability under *every* subleading perturbation.
In particular equality falls on the unstable side. -/
theorem robust_iff (h₂ : ∀ i, MemLp ((D i).contrast C) 2 q) (i : I) :
    (∀ V : ℕ → I → ℝ, Small w V →
      Tendsto (fun n => posterior (chargedEnergy D Xs ω b (v+V) n) i) atTop (𝓝 1)) ↔
      ∀ j, j ≠ i → |a| * √Var[(D j).contrast (D i); q] < d j - d i := by
  simp_rw [chargedEnergy_add]
  rw [Robustness.robust_iff h.weight hp (H.centered h hd) i]
  constructor
  · intro hh j hj
    obtain ⟨z, hz, he⟩ := (ref_interval C D h₂ j i (a := a)
      (s := |a| * √Var[(D j).contrast (D i); q])).mpr (by rw [abs_of_nonneg (by positivity)])
    have hb := hh _ (mem_image_of_mem _ hz) j hj
    linarith only [hb, he]
  rintro hh _ ⟨z, hz, rfl⟩ j hj
  have hu := (le_abs_self _).trans ((ref_interval C D h₂ j i (a := a)).mp ⟨z, hz, rfl⟩)
  linarith only [hu, hh j hj]

end SampleLaw

end Rati.SLT.Phase.Basin
