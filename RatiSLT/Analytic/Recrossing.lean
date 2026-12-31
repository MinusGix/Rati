/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Moderate
import RatiSLT.Analytic.PathSelection

/-!
# Fixed priors, recurrent log odds, and permanent selection

For posterior log odds use the difference of the *actual* empirical
local free energies, including any specified log prior ratio. The
Watanabe remainder tends to zero on the scales considered here. A
positive deterministic margin suffices at a single late date. To
guarantee concentration along the entire stream it must beat the
iterated-logarithm width. For nonconstant predictions even equality
allows all finite posterior odds to recur.

Only the contrast of the two reference log likelihoods needs moments.
-/

noncomputable section

namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {q : Measure X}
  [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X}
  {f : X → ℝ}

/-- At a prescribed late date, the normalized fluctuation vanishes. -/
theorem reading_zero (hiid : IsIIDSample q Xs P) (hf : Score q f) :
    Tendsto (fun x : ℕ × Ω => reading f x.1 (fun i => Xs i x.2)) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_inProbability.mpr fun δ hδ => ?_
  have he : Tendsto (fun n => cross q f f / (ε^2 * (2 * time n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((time_top.const_mul_atTop two_pos).const_mul_atTop
      (by positivity))
  filter_upwards [he.eventually_le_const hδ, time_top.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hn ht hp
  have hr := radius_pos hp ht
  let s := {z | ε * radius n ≤ |total f n z - 0|}
  have hs : MeasurableSet s := measurableSet_le measurable_const
    (((measurable_total hf.measurable n).sub measurable_const).abs)
  refine le_trans (measureReal_mono (s₂ := (fun ω i => Xs i ω) ⁻¹' s) ?_
    (measure_ne_top P _)) ?_
  · intro ω h
    change ¬dist (reading f n (fun i => Xs i ω)) 0 < ε at h
    rw [Real.dist_eq, sub_zero, reading, abs_div, abs_of_pos hr] at h
    exact (show _ ≤ |total f n (fun i => Xs i ω) - 0| by
      rw [sub_zero]; exact (le_div_iff₀ hr).mp (not_lt.mp h))
  rw [(preserving hiid).measureReal_preimage hs.nullMeasurableSet]
  have hv := meas_ge_le_variance_div_sq (hf.total_score n).second (mul_pos hε hr)
  rw [(hf.total_score n).zero, hf.sum_variance, mul_pow, radius, sq_sqrt (by positivity)] at hv
  refine le_trans ?_ hn
  apply ENNReal.toReal_le_of_le_ofReal (div_nonneg (cross_nonneg _ _) (by positivity))
  refine hv.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

/-- Endpoint recurrence and vanishing steps determine the whole
trace of a bounded real sequence. -/
theorem Slow.interval {x : ℕ → ℝ} {l r : ℝ} (hs : Slow x) (hm : ∀ n, x n ∈ Icc l r)
    (hl : MapClusterPt l atTop x) (hr : MapClusterPt r atTop x) :
    CompactTrace x (Icc l r) := by
  constructor
  · intro φ _
    exact isCompact_Icc.tendsto_subseq (x := x ∘ φ) fun n => hm (φ n)
  rintro z ⟨hx,hy⟩
  rcases hx.eq_or_lt with rfl|h
  · exact hl.tendsto_subseq
  rcases hy.eq_or_lt with rfl|h'
  · exact hr.tendsto_subseq
  exact (hs.between z (hl.frequently (gt_mem_nhds h))
    (hr.frequently (lt_mem_nhds h'))).tendsto_subseq

end Rati.SLT.Phase.Stream.LIL

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Rati.SLT.Phase.Stream.LIL

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {q : Measure X}
  [IsProbabilityMeasure q] {P : Measure Ω} {Xs : ℕ → Ω → X} {ω : Ω}
  {b v : ℕ → ℝ} {d : ℝ} (B C : Basin q)

/-- Log odds of C over B. The charge v is the log prior ratio C/B. -/
def pairOdds (Xs : ℕ → Ω → X) (ω : Ω) (b v : ℕ → ℝ) (n : ℕ) :=
  B.energy (b n) Xs (n,ω) - C.energy (b n) Xs (n,ω) + v n

/-- The deterministic center includes the order-one Laplace amplitudes. -/
def pairCenter (b v : ℕ → ℝ) (n : ℕ) :=
  B.anchoredCost C (n * b n) - C.anchoredCost C (n * b n) + v n

/-- The standard deviation of the reference contrast. -/
def width := √Var[B.contrast C; q]

theorem pairCenter_eq (b v : ℕ → ℝ) {n : ℕ} (ht : 1 < n * b n) :
    B.pairCenter C b v n = -(n * b n) * B.meanContrast C +
      (B.lam - C.lam) * log (n * b n) + ((C.m:ℝ) - B.m) * log (log (n * b n)) +
        (v n + log C.amplitude - log B.amplitude) := by
  have hz : C.meanContrast C = 0 := by simp [meanContrast, contrast]
  rw [pairCenter, anchoredCost, anchoredCost, hz, B.log_scale ht, C.log_scale ht]
  unfold profile Profile.basin Profile.realScore
  dsimp
  ring

theorem width_eq (h₂ : MemLp (B.contrast C) 2 q) :
    B.width C = √(cross q (B.refScore C) (B.refScore C)) := by
  rw [width, ← (B.refScore_score C h₂).variance]
  unfold refScore
  rw [variance_sub_const (X := B.contrast C) h₂.aestronglyMeasurable]

omit [MeasurableSpace Ω] in
private theorem identity (Xs : ℕ → Ω → X) (ω : Ω) (b v : ℕ → ℝ) (n : ℕ) :
    B.pairOdds C Xs ω b v n -
      (B.pairCenter C b v n - b n * total (B.refScore C) n (fun i => Xs i ω)) =
    (B.energy (b n) Xs (n,ω) - B.approximation (b n) (n * b n) Xs (n,ω) + log B.amplitude) -
    (C.energy (b n) Xs (n,ω) - C.approximation (b n) (n * b n) Xs (n,ω) + log C.amplitude) := by
  have hz : C.meanContrast C = 0 := by simp [meanContrast, contrast]
  rw [pairOdds, pairCenter, anchoredCost, anchoredCost, hz, B.refScore_sum C]
  unfold approximation
  ring

/-- What is needed from the data, before choosing the temperature
schedule, log priors, or desired limiting odds. -/
structure PairPath (Xs : ℕ → Ω → X) (ω : Ω) : Prop where
  sharp : Extremes (fun n => reading (B.refScore C) n (fun i => Xs i ω)) (B.width C)
  follow : ∀ b v : ℕ → ℝ, Moderate b → Follows b (B.pairCenter C b v)
    (fun n => reading (B.refScore C) n (fun i => Xs i ω)) (B.pairOdds C Xs ω b v)
  steps : ∀ b v : ℕ → ℝ, Moderate b → Slow (B.pairCenter C b v) → Slow (B.pairOdds C Xs ω b v)

theorem pair_path (hiid : IsIIDSample q Xs P) (h₃ : MemLp (B.contrast C) 3 q) :
    ∀ᵐ ω ∂P, B.PairPath C Xs ω := by
  have h₂ := h₃.mono_exponent (show (2:ENNReal) ≤ 3 by norm_num)
  have hs := iid_extremes hiid (B.refScore_score C h₂) (h₃.sub (memLp_const _))
  filter_upwards [B.tempering_path hiid, C.tempering_path hiid, hs] with ω hB hC he
  have ht (b v : ℕ → ℝ) (hb : Moderate b) :
      Tendsto (fun n => B.pairOdds C Xs ω b v n - (B.pairCenter C b v n -
        b n * total (B.refScore C) n (fun i => Xs i ω))) atTop (𝓝 0) := by
    have h₁ := (hB (fun x => b x.1) hb.cool hb.effective).energy_limit
    have h₂ := (hC (fun x => b x.1) hb.cool hb.effective).energy_limit
    rw [tendsto_map'_iff] at h₁ h₂
    have h := (h₁.add_const (log B.amplitude)).sub (h₂.add_const (log C.amplitude))
    rw [neg_add_cancel, neg_add_cancel, sub_zero] at h
    exact h.congr fun n => (identity B C Xs ω b v n).symm
  refine ⟨by rw [width_eq B C h₂]; exact he.1, ?_, ?_⟩
  · intro b v hb
    refine (ht b v hb).congr' ?_
    filter_upwards [time_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hp
    rw [reading, mul_assoc (b n), mul_div_cancel₀ _ (radius_pos hp hn).ne']
  intro b v hb hg
  have hh := (Slow.of_limit (ht b v hb)).add (hg.sub (he.2 b hb))
  simpa only [sub_add_cancel] using hh

namespace PairPath

omit [MeasurableSpace Ω]

variable {B C} (H : B.PairPath C Xs ω) (hb : Moderate b)
    (hg : Drift b (B.pairCenter C b v) d)
include H hb hg

theorem permanent (hd : B.width C < d) :
    Tendsto (B.pairOdds C Xs ω b v) atTop atTop :=
  H.sharp.permanent hb hg (H.follow b v hb) hd

/-- All positive drifts win on any subsequence of small fluctuations. -/
theorem along_quiet (hd : 0 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hc : Tendsto (fun l => reading (B.refScore C) (φ l) (fun k => Xs k ω)) atTop (𝓝 0)) :
    Tendsto (B.pairOdds C Xs ω b v ∘ φ) atTop atTop := by
  have h₁ := (hg.limit.comp hφ).sub hc
  rw [sub_zero] at h₁
  have h₂ := (hb.grows.comp hφ).atTop_mul_pos hd h₁
  have h₃ := H.follow b v hb
  unfold Follows at h₃
  refine (h₂.atTop_add (h₃.comp hφ)).congr' ?_
  filter_upwards [(hb.grows.comp hφ).eventually_gt_atTop 0] with l hl
  change 0 < b (φ l) * radius (φ l) at hl
  simp only [comp_apply, mul_sub, mul_div_cancel₀ _ hl.ne', add_sub_cancel]

/-- A strict margin is necessary when the predictions differ or the drift
is positive. This includes constant reference ratios with positive drift. -/
theorem permanent_iff (h : 0 < B.width C ∨ 0 < d) :
    Tendsto (B.pairOdds C Xs ω b v) atTop atTop ↔ B.width C < d := by
  by_cases hs : 0 < B.width C
  · exact H.sharp.permanent_iff hb hg (H.follow b v hb) hs
  exact ⟨fun _ => (not_lt.mp hs).trans_lt (h.resolve_left hs), H.permanent hb hg⟩

theorem reversal (hσ : 0 < B.width C) (hd : d ≤ B.width C) (A : ℝ) :
    ∃ᶠ n in atTop, B.pairOdds C Xs ω b v n < -A :=
  H.sharp.reversal hb hg (H.follow b v hb) hσ hd A

/-- Every finite log odds threshold recurs, even with unequal amplitudes. -/
theorem recurrent (hσ : 0 < B.width C) (hd : |d| ≤ B.width C) (r : ℝ) :
    MapClusterPt r atTop (B.pairOdds C Xs ω b v) :=
  (H.steps b v hb hg.slow).recurrent (H.sharp.both hb hg (H.follow b v hb) hσ hd) r

end PairPath

variable [IsProbabilityMeasure P]

private theorem odds_error (hiid : IsIIDSample q Xs P) (h₂ : MemLp (B.contrast C) 2 q)
    (hb : Moderate b) (v : ℕ → ℝ) :
    Tendsto (fun x : ℕ × Ω => B.pairOdds C Xs x.2 b v x.1 / (b x.1 * radius x.1) -
        B.pairCenter C b v x.1 / (b x.1 * radius x.1)) (inProbability P) (𝓝 0) := by
  have he (D : Basin q) := (D.tempering hiid (b := fun x => b x.1) (hb.zero.comp horizon)
    (hb.effective.comp horizon)).energy_limit.add_const (log D.amplitude)
  have ht := ((he B).sub (he C)).div_atTop (hb.grows.comp horizon)
  have hu := ht.sub (reading_zero hiid (B.refScore_score C h₂))
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [horizon.eventually hb.positive, horizon.eventually (eventually_gt_atTop 0),
    horizon.eventually (time_top.eventually_gt_atTop 0)] with ⟨n,ω⟩ hp hn hl
  change 0 < b n at hp
  change 0 < n at hn
  change 0 < time n at hl
  simp only [comp_apply, reading, ← identity B C Xs ω b v n]
  have hr := radius_pos hn hl
  field_simp
  ring

/-- At deterministic dates only the deterministic drift survives.
An L² reference contrast suffices for this half of the comparison. -/
theorem odds_limit (hiid : IsIIDSample q Xs P) (h₂ : MemLp (B.contrast C) 2 q)
    (hb : Moderate b) (hg : Drift b (B.pairCenter C b v) d) :
    Tendsto (fun x : ℕ × Ω => B.pairOdds C Xs x.2 b v x.1 / (b x.1 * radius x.1))
      (inProbability P) (𝓝 d) := by
  have h := (B.odds_error C hiid h₂ hb v).add (hg.limit.comp horizon)
  simpa only [comp_apply, sub_add_cancel, zero_add] using h

/-- A gap on a strictly larger scale goes to infinity in probability
and along every path with the iterated-logarithm bound. -/
theorem odds_far (hiid : IsIIDSample q Xs P) (h₂ : MemLp (B.contrast C) 2 q)
    (hb : Moderate b)
    (hg : Tendsto (fun n => B.pairCenter C b v n / (b n * radius n)) atTop atTop) :
    Tendsto (fun x : ℕ × Ω => B.pairOdds C Xs x.2 b v x.1) (inProbability P) atTop := by
  have h := (hg.comp horizon).atTop_add (B.odds_error C hiid h₂ hb v)
  have he := hb.grows.comp (horizon (P := P))
  refine (he.atTop_mul_atTop₀ h).congr' ?_
  filter_upwards [he.eventually_gt_atTop 0] with x hx
  simp only [comp_apply, add_sub_cancel]
  exact mul_div_cancel₀ _ hx.ne'

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem PairPath.far {B C : Basin q} (H : B.PairPath C Xs ω) (hb : Moderate b)
    (hg : Tendsto (fun n => B.pairCenter C b v n / (b n * radius n)) atTop atTop) :
    Tendsto (B.pairOdds C Xs ω b v) atTop atTop := by
  let y n := reading (B.refScore C) n (fun i => Xs i ω)
  let K := B.width C + 1
  have hh := hb.grows.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-K) hg)
  have ht : Tendsto (fun n => B.pairCenter C b v n - b n * radius n * y n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hh
    filter_upwards [hb.grows.eventually_gt_atTop 0, H.sharp.upper K (lt_add_one _)]
      with n hn hy
    rw [mul_add, mul_div_cancel₀ _ hn.ne', mul_neg, ← sub_eq_add_neg]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (abs_lt.mp hy).2.le hn.le) _
  exact (ht.atTop_add (H.follow b v hb)).congr fun _ => by ring

theorem odds_positive (hiid : IsIIDSample q Xs P) (h₂ : MemLp (B.contrast C) 2 q)
    (hb : Moderate b) (hg : Drift b (B.pairCenter C b v) d) (hd : 0 < d) :
    Tendsto (fun x : ℕ × Ω => B.pairOdds C Xs x.2 b v x.1) (inProbability P) atTop := by
  have he := hb.grows.comp (horizon (P := P))
  refine (he.atTop_mul_pos hd (B.odds_limit C hiid h₂ hb hg)).congr' ?_
  filter_upwards [he.eventually_gt_atTop 0] with x hx
  exact mul_div_cancel₀ _ hx.ne'

variable [Fintype I] [Nonempty I] (D : I → Basin q) {w : ℕ → I → ℝ} {δ : I → ℝ}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [MeasurableSpace Ω]
  [Fintype I] [Nonempty I] in
theorem charged_gap (Xs : ℕ → Ω → X) (ω : Ω) (b : ℕ → ℝ) (w : ℕ → I → ℝ) (j i : I) (n : ℕ) :
    chargedEnergy D Xs ω b w n j - chargedEnergy D Xs ω b w n i =
    (D j).pairOdds (D i) Xs ω b (fun k => w k j - w k i) n := by
  simp only [chargedEnergy, pairOdds]
  ring

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [MeasurableSpace Ω] in
/-- Slow odds within the surviving family suffice for vanishing steps
of the whole posterior. There is no step bound on vanishing labels. -/
theorem slow_posterior (F : ℕ → I → ℝ) (i : I) {S : Set I} (hi : i ∈ S)
    (hs : ∀ j ∈ S, j ≠ i → Slow (fun n => F n j - F n i))
    (ho : ∀ j ∉ S, Tendsto (fun n => F n j - F n i) atTop atTop) :
    ∀ j, Slow (fun n => posterior (F n) j) := by
  have he (j : I) (hj : j ∈ S) : Slow (fun n => F n j - F n i) := by
    by_cases h : j = i
    · simp [h, Slow]
    exact hs j hj h
  have ht : Tendsto (fun n => Gibbs.law S (-F (n+1)) - Gibbs.law S (-F n)) atTop (𝓝 0) := by
    apply Gibbs.tracks (u := fun n => -F (n+1)) (v := fun n => -F n)
      ⟨i,hi⟩ (Subset.refl _)
    · intro j hj
      exact tendsto_const_nhds.congr fun _ => (Gibbs.zero hj _).symm
    intro j hj k hk
    have hh := (he k hk).sub (he j hj)
    unfold Slow at hh
    exact hh.congr fun _ => by simp only [Pi.neg_apply]; ring
  have hu : Tendsto (fun n => (posterior (F n)).prob - Gibbs.law S (-F n)) atTop (𝓝 0) := by
    apply Gibbs.posterior_tracks (v := fun n => -F n) ⟨i,hi⟩
    · exact fun j hj => ⟨i, ho j hj⟩
    intro j _ k _
    simp
  intro j
  have hv : Slow (fun n => Gibbs.law S (-F n) j) := tendsto_pi_nhds.mp ht j
  have ha := (Slow.of_limit (tendsto_pi_nhds.mp hu j)).add hv
  simpa only [Pi.sub_apply, sub_add_cancel] using ha

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [MeasurableSpace Ω] in
private theorem full_interval {F : ℕ → I → ℝ} {i j : I}
    (hs : Slow (fun n => posterior (F n) i))
    (h₁ : MapClusterPt 1 atTop (fun n => posterior (F n) i))
    (hr : ∀ A : ℝ, ∃ᶠ n in atTop, F n j - F n i < -A) (r : ℝ) :
    MapClusterPt r atTop (fun n => posterior (F n) i) ↔ r ∈ Icc (0:ℝ) 1 := by
  have hl (t : ℝ) (ht : 0 < t) : ∃ᶠ n in atTop, posterior (F n) i < t := by
    apply (hr (-log t)).mono
    intro n hn
    rw [neg_neg] at hn
    exact (posterior_le_odds _ i j).trans_lt ((exp_lt_exp.mpr hn).trans_eq (exp_log ht))
  have hm (n : ℕ) : posterior (F n) i ∈ Icc (0 : ℝ) 1 := ⟨(posterior_pos _ _).le,
    (posterior_le_odds _ i i).trans (by rw [sub_self, exp_zero])⟩
  suffices h₀ : MapClusterPt 0 atTop (fun n => posterior (F n) i) from
    (hs.interval hm h₀ h₁).cluster_iff
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hs
  refine (hl ε hε).mono fun n hn => he ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (posterior_pos _ _)]
  exact hn

/-- A positive deterministic drift against every rival suffices for
concentration at a prescribed late date. -/
theorem dated_selection (hiid : IsIIDSample q Xs P) (i : I) (hb : Moderate b)
    (h₂ : ∀ j, j ≠ i → MemLp ((D j).contrast (D i)) 2 q)
    (hg : ∀ j, j ≠ i →
      Drift b ((D j).pairCenter (D i) b (fun n => w n j - w n i)) (δ j))
    (hd : ∀ j, j ≠ i → 0 < δ j) :
    Tendsto (fun x : ℕ × Ω => posterior (chargedEnergy D Xs x.2 b w x.1) i)
      (inProbability P) (𝓝 1) := by
  rw [posterior_tendsto_one_iff]
  intro j hj
  simp_rw [charged_gap]
  exact (D j).odds_positive (D i) hiid (h₂ j hj) hb (hg j hj) (hd j hj)

/-! ## A single event for all comparison schedules -/

/-- The face is the set of labels with a finite normalized drift.
All other rivals pay a diverging normalized gap. -/
structure FaceDrift (D : I → Basin q) (i : I) (b : ℕ → ℝ) (w : ℕ → I → ℝ) (S : Set I)
    (δ : I → ℝ) : Prop where
  member : i ∈ S
  drift : ∀ j ∈ S, j ≠ i → Drift b ((D j).pairCenter (D i) b (fun n => w n j - w n i)) (δ j)
  pos : ∀ j ∈ S, j ≠ i → 0 < δ j
  far : ∀ j ∉ S, Tendsto (fun n => (D j).pairCenter (D i) b
    (fun k => w k j - w k i) n / (b n * radius n)) atTop atTop

/-- The second-moment assertion is valid even with faster separated labels. -/
theorem FaceDrift.dated {D : I → Basin q} {i : I} {S : Set I}
    (H : FaceDrift D i b w S δ) (hiid : IsIIDSample q Xs P) (hb : Moderate b)
    (h₂ : ∀ j, j ≠ i → MemLp ((D j).contrast (D i)) 2 q) :
    Tendsto (fun x : ℕ × Ω => posterior (chargedEnergy D Xs x.2 b w x.1) i)
      (inProbability P) (𝓝 1) := by
  rw [posterior_tendsto_one_iff]
  intro j hj
  simp_rw [charged_gap]
  by_cases he : j ∈ S
  · exact (D j).odds_positive (D i) hiid (h₂ j hj) hb (H.drift j he hj) (H.pos j he hj)
  exact (D j).odds_far (D i) hiid (h₂ j hj) hb (H.far j he)

/-- All reference fluctuations return close to zero together. -/
structure FamilyPath (D : I → Basin q) (i : I) (Xs : ℕ → Ω → X) (ω : Ω) : Prop where
  pair : ∀ j, j ≠ i → (D j).PairPath (D i) Xs ω
  quiet : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j,
    Tendsto (fun l => reading ((D j).refScore (D i)) (φ l) (fun k => Xs k ω)) atTop (𝓝 0)

omit [IsProbabilityMeasure P] [Fintype I] [Nonempty I] in
theorem family_path [Finite I] (hiid : IsIIDSample q Xs P) (i : I)
    (h₃ : ∀ j, j ≠ i → MemLp ((D j).contrast (D i)) 3 q) :
    ∀ᵐ ω ∂P, FamilyPath D i Xs ω := by
  let _ := Fintype.ofFinite I
  have h₂ (j : I) : MemLp ((D j).contrast (D i)) 2 q := by
    by_cases h : j = i
    · simp [h, contrast]
    exact (h₃ j h).mono_exponent (by norm_num)
  have hz : (0:I → ℝ) ∈ refEllipsoid (D i) D := by
    intro u
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
    exact cross_nonneg _ _
  filter_upwards [sample_law (D i) D hiid h₂, ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
    (D j).pair_path (D i) hiid (h₃ j hj)] with ω hω h
  obtain ⟨φ,hφ,ht⟩ := hω.trace.reach _ hz
  exact ⟨h,φ,hφ,tendsto_pi_nhds.mp ht⟩

section FamilyPath

variable {D : I → Basin q} {i : I} {S : Set I}
  (H : FamilyPath D i Xs ω) (hb : Moderate b) (hD : FaceDrift D i b w S δ)

include H hb hD
omit [MeasurableSpace Ω] [IsProbabilityMeasure P]

omit [Fintype I] [Nonempty I] in
theorem FamilyPath.off_face (j : I) (hj : j ∉ S) : Tendsto (fun n =>
    chargedEnergy D Xs ω b w n j - chargedEnergy D Xs ω b w n i) atTop atTop := by
  simp_rw [charged_gap]
  exact (H.pair j (fun he => hj (he.symm ▸ hD.member))).far hb (hD.far j hj)

/-- Single-step changes vanish for each actual posterior weight. -/
theorem FamilyPath.slow (j : I) :
    Slow (fun n => posterior (chargedEnergy D Xs ω b w n) j) := by
  refine slow_posterior (chargedEnergy D Xs ω b w) i hD.member ?_ (H.off_face hb hD) j
  intro l hl hli
  simp_rw [charged_gap]
  exact (H.pair l hli).steps _ _ hb (hD.drift l hl hli).slow

/-- Concentration on every subsequence with small simultaneous reference
fluctuations. This lets different readers coordinate their return dates. -/
theorem FamilyPath.along_quiet {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hc : ∀ j, Tendsto (fun l =>
      reading ((D j).refScore (D i)) (φ l) (fun k => Xs k ω)) atTop (𝓝 0)) :
    Tendsto (fun l => posterior (chargedEnergy D Xs ω b w (φ l)) i) atTop (𝓝 1) := by
  rw [posterior_tendsto_one_iff]
  intro k hk
  by_cases hm : k ∈ S
  swap
  · exact (H.off_face hb hD k hm).comp hφ
  simp_rw [charged_gap]
  exact (H.pair k hk).along_quiet hb (hD.drift k hm hk) (hD.pos k hm hk) hφ (hc k)

/-- A pathwise version with a universal quantifier over schedules. The
quiet subsequence is independent of the temperature and the charges. -/
theorem FamilyPath.recross :
    (Tendsto (fun n => posterior (chargedEnergy D Xs ω b w n) i) atTop (𝓝 1) ↔
      ∀ j ∈ S, j ≠ i → (D j).width (D i) < δ j) ∧
    ((∃ j ∈ S, j ≠ i ∧ δ j ≤ (D j).width (D i)) → ∀ p : ℝ,
      MapClusterPt p atTop (fun n => posterior (chargedEnergy D Xs ω b w n) i) ↔
        p ∈ Icc (0:ℝ) 1) := by
  constructor
  · rw [posterior_tendsto_one_iff]
    constructor
    · intro hu j he hj
      have hh := hu j hj
      simp_rw [charged_gap] at hh
      exact ((H.pair j hj).permanent_iff hb (hD.drift j he hj) (Or.inr (hD.pos j he hj))).mp hh
    intro hu j hj
    by_cases he : j ∈ S
    · simp_rw [charged_gap]
      exact (H.pair j hj).permanent hb (hD.drift j he hj) (hu j he hj)
    exact H.off_face hb hD j he
  rintro ⟨j,hm,hj,he⟩
  obtain ⟨φ,hφ,hc⟩ := H.quiet
  have hω := H.along_quiet hb hD hφ.tendsto_atTop hc
  refine full_interval (j := j) (H.slow hb hD i)
    (MapClusterPt.of_comp hφ.tendsto_atTop hω.mapClusterPt) ?_
  simp_rw [charged_gap]
  exact (H.pair j hj).reversal hb (hD.drift j hm hj) ((hD.pos j hm hj).trans_le he) he

end FamilyPath

/-- Finite-family criterion with arbitrary dependence between the
competing reference predictions. A single challenger at the critical
threshold makes *every* probability recur for the leading label. -/
theorem recrossing (hiid : IsIIDSample q Xs P) (i : I) (hb : Moderate b)
    (h₃ : ∀ j, j ≠ i → MemLp ((D j).contrast (D i)) 3 q)
    (hg : ∀ j, j ≠ i →
      Drift b ((D j).pairCenter (D i) b (fun n => w n j - w n i)) (δ j))
    (hd : ∀ j, j ≠ i → 0 < δ j) :
    Tendsto (fun x : ℕ × Ω => posterior (chargedEnergy D Xs x.2 b w x.1) i)
      (inProbability P) (𝓝 1) ∧
    ∀ᵐ ω ∂P,
      (Tendsto (fun n => posterior (chargedEnergy D Xs ω b w n) i) atTop (𝓝 1) ↔
        ∀ j, j ≠ i → (D j).width (D i) < δ j) ∧
      ((∃ j, j ≠ i ∧ δ j ≤ (D j).width (D i)) → ∀ p : ℝ,
        MapClusterPt p atTop (fun n => posterior (chargedEnergy D Xs ω b w n) i) ↔
          p ∈ Icc (0:ℝ) 1) := by
  have hD : FaceDrift D i b w univ δ := ⟨mem_univ i, fun j _ => hg j, fun j _ => hd j,
    fun j hj => (hj (mem_univ _)).elim⟩
  refine ⟨hD.dated hiid hb (fun j hj => (h₃ j hj).mono_exponent (by norm_num)), ?_⟩
  filter_upwards [family_path D hiid i h₃] with ω h
  simpa only [mem_univ, forall_const, true_and] using h.recross hb hD

end Rati.SLT.Phase.Basin
