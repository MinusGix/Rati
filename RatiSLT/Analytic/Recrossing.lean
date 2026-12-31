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

/-- At deterministic dates only the deterministic drift survives.
An L² reference contrast suffices for this half of the comparison. -/
theorem odds_limit (hiid : IsIIDSample q Xs P) (h₂ : MemLp (B.contrast C) 2 q)
    (hb : Moderate b) (hg : Drift b (B.pairCenter C b v) d) :
    Tendsto (fun x : ℕ × Ω => B.pairOdds C Xs x.2 b v x.1 / (b x.1 * radius x.1))
      (inProbability P) (𝓝 d) := by
  have he (D : Basin q) := (D.tempering hiid (b := fun x => b x.1) (hb.zero.comp horizon)
    (hb.effective.comp horizon)).energy_limit.add_const (log D.amplitude)
  have ht := ((he B).sub (he C)).div_atTop (hb.grows.comp horizon)
  have hu := ((hg.limit.comp horizon).sub (reading_zero hiid (B.refScore_score C h₂))).add ht
  rw [sub_zero, add_zero] at hu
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
/-- Pairwise control relative to i implies small one-date changes of the
whole normalized posterior. No posterior lower bound is required. -/
theorem slow_posterior (F : ℕ → I → ℝ) (i : I)
    (hs : ∀ j, j ≠ i → Slow (fun n => F n j - F n i)) :
    ∀ j, Slow (fun n => posterior (F n) j) := by
  have he (j : I) : Slow (fun n => F n j - F n i) := by
    by_cases hj : j = i
    · simp [hj, Slow]
    exact hs j hj
  have ht : Tendsto (fun n => (posterior (F (n+1))).prob - (posterior (F n)).prob)
      atTop (𝓝 0) := by
    simp only [Gibbs.posterior_eq]
    apply Gibbs.tracks (u := fun n => -F (n+1)) (v := fun n => -F n)
      univ_nonempty (Subset.refl _)
    · exact fun _ h => (h (mem_univ _)).elim
    intro j _ k _
    have hh := (he k).sub (he j)
    unfold Slow at hh
    exact hh.congr fun _ => by simp only [Pi.neg_apply]; ring
  exact tendsto_pi_nhds.mp ht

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
  constructor
  · intro h
    obtain ⟨φ, _, ht⟩ := h.tendsto_subseq
    apply isClosed_Icc.mem_of_tendsto ht
    exact .of_forall fun n => ⟨(posterior_pos _ _).le,
      (posterior_le_odds _ i i).trans (by rw [sub_self, exp_zero])⟩
  rintro ⟨h₀,hu⟩
  rcases h₀.eq_or_lt with rfl|h
  · rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hs
    refine (hl ε hε).mono fun n hn => he ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (posterior_pos _ _)]
    exact hn
  rcases hu.eq_or_lt with rfl|h'
  · exact h₁
  exact hs.between r (hl r h) (h₁.frequently (lt_mem_nhds h'))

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
  have ht := dated_selection D hiid i hb
    (fun j hj => (h₃ j hj).mono_exponent (by norm_num)) hg hd
  obtain ⟨φ,hφ,hc⟩ := (tendsto_inProbability_iff.mp ht).exists_seq_tendsto_ae
  refine ⟨ht, ?_⟩
  filter_upwards [hc, ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
    (D j).pair_path (D i) hiid (h₃ j hj)] with ω hω h
  constructor
  · rw [posterior_tendsto_one_iff]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp_rw [charged_gap]
    exact (h j hj).permanent_iff hb (hg j hj) (Or.inr (hd j hj))
  rintro ⟨j,hj,he⟩
  have hs := slow_posterior (chargedEnergy D Xs ω b w) i (fun l hl => by
    simp_rw [charged_gap]
    exact (h l hl).steps _ _ hb (hg l hl).slow)
  refine full_interval (j := j) (hs i)
    (MapClusterPt.of_comp hφ.tendsto_atTop hω.mapClusterPt) ?_
  simp_rw [charged_gap]
  exact (h j hj).reversal hb (hg j hj) ((hd j hj).trans_le he) he

end Rati.SLT.Phase.Basin
