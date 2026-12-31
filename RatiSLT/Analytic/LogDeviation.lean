/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.StreamControl
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Moderate deviations for the reference predictions

Almost-sure comparisons of singular evidence require deviations on
the scale √(2 n log log n). For a finite list of centered statistics,
an exponential change of density towards a common direction h gives
a lower bound on the chance of approaching all the covariances with h.

This part uses bounded statistics. The passage to finite second moments
will use the subadditive upper estimate of `IteratedLog` for the error.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {f h : X → ℝ} {n : ℕ} {a b c ε : ℝ}

/-- Centered observations at the second moment endpoint. -/
structure Score (q : Measure X) (f : X → ℝ) : Prop where
  measurable : Measurable f
  second : MemLp f 2 q
  zero : ∫ x, f x ∂q = 0

/-- Bounded approximants used in changes of density. -/
structure Bounded (q : Measure X) (f : X → ℝ) : Prop extends Score q f where
  bound : ∃ M : ℝ, ∀ x, |f x| ≤ M

def cross (q : Measure X) (f h : X → ℝ) := ∫ x, f x * h x ∂q

theorem cross_self (q : Measure X) (f : X → ℝ) :
    cross q f f = ∫ x, f x ^ 2 ∂q := by simp only [cross, sq]

theorem cross_nonneg (q : Measure X) (f : X → ℝ) : 0 ≤ cross q f f :=
  integral_nonneg fun _ => mul_self_nonneg _

omit [IsProbabilityMeasure q] in
theorem cross_comm (q : Measure X) (f h : X → ℝ) :
    cross q f h = cross q h f := by simp only [cross, mul_comm]

theorem Score.integrable (hf : Score q f) : Integrable f q := hf.second.integrable (by norm_num)

theorem Score.combine (hh : Score q h) (hf : Score q f) (a : ℝ) :
    Score q (fun x => h x + a * f x) := by
  refine ⟨hh.measurable.add (measurable_const.mul hf.measurable),
    hh.second.add (hf.second.const_mul a), ?_⟩
  rw [integral_add hh.integrable (hf.integrable.const_mul a), integral_const_mul, hh.zero,
    hf.zero, mul_zero, add_zero]

theorem Bounded.combine (hh : Bounded q h) (hf : Bounded q f) (a : ℝ) :
    Bounded q (fun x => h x + a * f x) := by
  obtain ⟨M, hm⟩ := hh.bound
  obtain ⟨N, hn⟩ := hf.bound
  refine ⟨hh.toScore.combine hf.toScore a, M + |a| * N, fun x =>
    (abs_add_le _ _).trans (add_le_add (hm _) ?_)⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hn _) (abs_nonneg _)

omit [IsProbabilityMeasure q] in
theorem cross_combine (hh : Score q h) (hf : Score q f) (a : ℝ) :
    cross q (fun x => h x + a * f x) (fun x => h x + a * f x) =
      cross q h h + 2*a*cross q f h + a^2*cross q f f := by
  have hh' : Integrable (fun x => h x * h x) q := hh.second.integrable_mul hh.second
  have hf' : Integrable (fun x => 2*a*(f x*h x)) q :=
    (hf.second.integrable_mul hh.second).const_mul (2*a)
  have hd : Integrable (fun x => a^2*(f x*f x)) q :=
    (hf.second.integrable_mul hf.second).const_mul (a^2)
  unfold cross
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hh' hf',
    ← integral_add (f := fun x => h x * h x + 2*a*(f x*h x)) (hh'.add hf') hd]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp
  ring

def time (n : ℕ) := log (log n)
def radius (n : ℕ) := √(2 * time n * n)
def rate (n : ℕ) := radius n / n

theorem time_top : Tendsto time atTop atTop := tendsto_log_atTop.comp Profile.log_top

theorem radius_pos (hn : 0 < n) (hl : 0 < time n) : 0 < radius n := by
  unfold radius
  positivity

theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  have h₁ := Profile.logLog_div_log.mul
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop)
  have h₂ := (h₁.const_mul 2).sqrt
  simp only [mul_zero, sqrt_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 0, Profile.log_top.eventually_gt_atTop 0,
    time_top.eventually_gt_atTop 0] with n hn hu ht
  have h : (0 : ℝ) < n := by positivity
  change √(2 * (time n / log n * (log n / n))) = rate n
  unfold rate radius
  rw [show √(2 * time n * n) / n = √(2 * time n * n / (n : ℝ)^2) by
    rw [sqrt_div (by positivity), sqrt_sq h.le]]
  congr 1
  field_simp

def total (f : X → ℝ) (n : ℕ) (z : ℕ → X) := ∑ i ∈ Finset.range n, f (z i)
def reading (f : X → ℝ) (n : ℕ) (z : ℕ → X) := total f n z / radius n

theorem measurable_total (hf : Measurable f) (n : ℕ) : Measurable (total f n) :=
  Finset.measurable_fun_sum _ fun _ _ => hf.comp (measurable_pi_apply _)

theorem measurable_reading (hf : Measurable f) (n : ℕ) : Measurable (reading f n) :=
  (measurable_total hf n).div_const _

omit [MeasurableSpace X] in
theorem reading_combine (h f : X → ℝ) (a : ℝ) (n : ℕ) (z : ℕ → X) :
    reading (fun x => h x + a * f x) n z = reading h n z + a * reading f n z := by
  simp only [reading, total, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Log normalizer per unit of iterated logarithm. -/
def normalized (q : Measure X) (f : X → ℝ) (n : ℕ) :=
  n * cgf f q (rate n) / time n

private theorem exp_bounded {Y : Type*} [MeasurableSpace Y] {p : Measure Y} [IsFiniteMeasure p]
    {u : Y → ℝ} (hu : Measurable u) {M : ℝ} (hb : ∀ y, |u y| ≤ M) (a : ℝ) :
    Integrable (fun y => exp (a * u y)) p := by
  refine (integrable_const (exp (|a| * M))).mono'
    (measurable_const.mul hu).exp.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem Bounded.exp_int (hf : Bounded q f) (a : ℝ) :
    Integrable (fun x => exp (a * f x)) q :=
  exp_bounded hf.measurable hf.bound.choose_spec a

theorem Bounded.normalized_limit (hf : Bounded q f) :
    Tendsto (normalized q f) atTop (𝓝 (cross q f f)) := by
  have h : interior (integrableExpSet f q) = univ := by
    rw [eq_univ_of_forall (show ∀ t, t ∈ integrableExpSet f q from hf.exp_int), interior_univ]
  have ht := time_top.eventually_gt_atTop 0
  have he : ∀ᶠ n in atTop, ∃ u, 0 < u ∧ u < rate n ∧
      normalized q f n = iteratedDeriv 2 (cgf f q) u := by
    filter_upwards [eventually_gt_atTop 0, ht] with n hn hl
    have hp : (0 : ℝ) < n := by positivity
    have hr : 0 < rate n := div_pos (radius_pos hn hl) hp
    obtain ⟨u, hu, hu'⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul hr hf.zero
      (by rw [h]; exact subset_univ _)
    refine ⟨u, hu.1, hu.2, ?_⟩
    unfold normalized
    rw [hu', rate, div_pow, radius, sq_sqrt (by positivity)]
    field_simp
  have ha : AnalyticOnNhd ℝ (cgf f q) univ := h ▸ analyticOnNhd_cgf
  have hc := (ha.contDiff (n := 2)).continuous_iteratedDeriv 2 (by norm_num)
  have h₀ : 0 ∈ interior (integrableExpSet f q) := by rw [h]; trivial
  have hd : iteratedDeriv 2 (cgf f q) 0 = cross q f f := by
    rw [iteratedDeriv_two_cgf h₀, deriv_cgf_zero h₀, hf.zero, cross_self]
    simp
  rw [← hd]
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt hs)
  filter_upwards [he, rate_zero.eventually_lt_const hδ] with n hn hr
  obtain ⟨u, hu, hu', hu''⟩ := hn
  rw [mem_preimage, hu'']
  exact hδ' (show u ∈ Metric.ball 0 δ by simpa [Real.dist_eq, abs_of_pos hu] using hu'.trans hr)

/-- Likelihood ratio for an exponential change of measure. -/
def density (q : Measure X) (f : X → ℝ) (t : ℝ) (n : ℕ) (z : ℕ → X) :=
  exp (t * total f n z - n * cgf f q t)

theorem Bounded.density_int (hf : Bounded q f) (t : ℝ) (n : ℕ) :
    Integrable (density q f t n) (law q) := by
  obtain ⟨M, hm⟩ := hf.bound
  have hb (z : ℕ → X) : |total f n z| ≤ n * M :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => hm (z i)))
  unfold density
  simp only [exp_sub]
  exact (exp_bounded (measurable_total hf.measurable _) hb t).div_const _

theorem Bounded.mean_one (hf : Bounded q f) (t : ℝ) (n : ℕ) :
    ∫ z, density q f t n z ∂law q = 1 := by
  let Y := fun i => f ∘ obs i
  have he (i : ℕ) : mgf (Y i) (law q) t = mgf f q t := by
    have hm := (iid q).measurePreserving i
    exact (integral_map hm.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x => exp (t * f x)) _ from
        (measurable_const.mul hf.measurable).exp.aestronglyMeasurable)).symm.trans
        (congrArg (fun p => mgf f p t) hm.map_eq)
  have hi : iIndepFun Y (law q) := (iid q).indep.comp (fun _ => f) (fun _ => hf.measurable)
  have ht : total f n = ∑ i ∈ Finset.range n, Y i := by
    ext z
    rw [Finset.sum_apply]
    rfl
  unfold density
  simp only [exp_sub]
  rw [integral_div, ht]
  change mgf (∑ i ∈ Finset.range n, Y i) (law q) t / _ = _
  rw [hi.mgf_sum (fun i => hf.measurable.comp ((iid q).measurePreserving i).measurable)]
  simp only [he, Finset.prod_const, Finset.card_range, exp_nat_mul, cgf,
    exp_log (mgf_pos (hf.exp_int t))]
  exact div_self (by have := mgf_pos (hf.exp_int t); positivity)

theorem log_density (q : Measure X) (f : X → ℝ) (z : ℕ → X)
    (hn : 0 < n) (hl : 0 < time n) :
    density q f (rate n) n z =
      exp (time n * (2 * reading f n z - normalized q f n)) := by
  unfold density reading normalized rate
  congr 1
  have hp := radius_pos hn hl
  have hs : radius n ^ 2 = 2 * time n * n := sq_sqrt (by positivity)
  field_simp
  linear_combination total f n z * hs


omit [IsProbabilityMeasure q] in
theorem Bounded.neg (hf : Bounded q f) : Bounded q (fun x => -f x) := by
  obtain ⟨M, hm⟩ := hf.bound
  exact ⟨⟨hf.measurable.neg, hf.second.neg, by rw [integral_neg, hf.zero, neg_zero]⟩,
    M, fun x => by simpa only [abs_neg] using hm x⟩

omit [IsProbabilityMeasure q] in
theorem cross_neg (f h : X → ℝ) (q : Measure X) :
    cross q (fun x => -f x) h = -cross q f h := by
  simp only [cross, neg_mul, integral_neg]

omit [MeasurableSpace X] in
theorem reading_neg (f : X → ℝ) (n : ℕ) (z : ℕ → X) :
    reading (fun x => -f x) n z = -reading f n z := by
  simp only [reading, total, Finset.sum_neg_distrib, neg_div]

/-- A single upper tail under the tilted density. Its total weight
tends to zero even when the direction has zero covariance with f. -/
private theorem tail (hf : Bounded q f) (hh : Bounded q h) (he : 0 < ε) :
    Tendsto (fun n => ∫ z in {z | cross q f h + ε ≤ reading f n z},
      density q h (rate n) n z ∂law q) atTop (𝓝 0) := by
  have hv := cross_nonneg q f
  let a := ε / (cross q f f + 1)
  have ha : 0 < a := by unfold a; positivity
  let g := fun x => h x + a * f x
  have hg : Bounded q g := hh.combine hf a
  let L := 2*a*(cross q f h + ε)
  let d n := L + normalized q h n - normalized q g n
  have hd : Tendsto d atTop (𝓝 (L + cross q h h - cross q g g)) :=
    (hh.normalized_limit.const_add L).sub hg.normalized_limit
  have hp : 0 < L + cross q h h - cross q g g := by
    have hae : a*(cross q f f + 1) = ε := div_mul_cancel₀ _ (by positivity)
    unfold L g
    rw [cross_combine hh.toScore hf.toScore]
    linarith only [mul_pos ha he, sq_pos_of_pos ha, congrArg (a * ·) hae]
  have hn : Tendsto (fun n => exp (-(time n * d n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (time_top.atTop_mul_pos hp hd))
  refine squeeze_zero' (.of_forall fun n =>
    integral_nonneg fun _ => (exp_pos _).le) ?_ hn
  filter_upwards [eventually_gt_atTop 0, time_top.eventually_gt_atTop 0] with n hn hl
  let S := {z | cross q f h + ε ≤ reading f n z}
  have hm : MeasurableSet S := measurableSet_le measurable_const
    (measurable_reading hf.measurable _)
  have hle : S.indicator (density q h (rate n) n) ≤
      fun z => exp (-(time n * d n)) * density q g (rate n) n z := by
    intro z
    dsimp only
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, log_density _ _ _ hn hl, log_density _ _ _ hn hl,
        ← exp_add, exp_le_exp]
      have ht : L ≤ 2*a*reading f n z := mul_le_mul_of_nonneg_left hz (by positivity)
      unfold d
      rw [show reading g n z = _ from reading_combine h f a n z]
      linarith only [mul_le_mul_of_nonneg_left ht hl.le]
    rw [indicator_of_notMem hz]
    exact mul_nonneg (exp_pos _).le (exp_pos _).le
  have hb := integral_mono ((hh.density_int _ _).indicator hm)
    ((hg.density_int _ _).const_mul _) hle
  rwa [integral_indicator hm, integral_const_mul, hg.mean_one, mul_one] at hb

/-- A finite family of strict two-sided tests under the same change
of density. -/
def box (q : Measure X) (F : I → X → ℝ) (h : X → ℝ) (ε : ℝ) (n : ℕ) :=
  {z : ℕ → X | ∀ i, |reading (F i) n z - cross q (F i) h| < ε}

variable {F : I → X → ℝ}

omit [IsProbabilityMeasure q] in
theorem measurable_box [Countable I] (q : Measure X) (hm : ∀ i, Measurable (F i))
    (h : X → ℝ) (ε : ℝ) (n : ℕ) : MeasurableSet (box q F h ε n) := by
  unfold box
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    ((measurable_reading (hm i) _).sub measurable_const).abs measurable_const

private def miss (q : Measure X) (f h : X → ℝ) (ε : ℝ) (n : ℕ) :=
  {z | cross q f h + ε ≤ reading f n z}.indicator (density q h (rate n) n) +
  {z | cross q (fun x => -f x) h + ε ≤ reading (fun x => -f x) n z}.indicator
    (density q h (rate n) n)

private theorem miss_int (hf : Bounded q f) (hh : Bounded q h) (ε : ℝ) (n : ℕ) :
    Integrable (miss q f h ε n) (law q) :=
  ((hh.density_int _ _).indicator (measurableSet_le measurable_const
    (measurable_reading hf.measurable _))).add
    ((hh.density_int _ _).indicator (measurableSet_le measurable_const
      (measurable_reading hf.measurable.neg _)))

private theorem miss_small (hf : Bounded q f) (hh : Bounded q h) (he : 0 < ε) :
    Tendsto (fun n => ∫ z, miss q f h ε n z ∂law q) atTop (𝓝 0) := by
  have ht := (tail hf hh he).add (tail hf.neg hh he)
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  let T (g : X → ℝ) := {z | cross q g h + ε ≤ reading g n z}
  have h₁ : MeasurableSet (T f) := measurableSet_le measurable_const
    (measurable_reading hf.measurable _)
  have h₂ : MeasurableSet (T (fun x => -f x)) := measurableSet_le measurable_const
    (measurable_reading hf.measurable.neg _)
  unfold miss
  simp only [Pi.add_apply]
  rw [integral_add ((hh.density_int _ _).indicator h₁)
    ((hh.density_int _ _).indicator h₂), integral_indicator h₁, integral_indicator h₂]


omit [IsProbabilityMeasure q] in
private theorem miss_nonneg (q : Measure X) (f h : X → ℝ) (ε : ℝ) (n : ℕ) (z : ℕ → X) :
    0 ≤ miss q f h ε n z :=
  add_nonneg (indicator_nonneg (fun _ _ => (exp_pos _).le) z)
    (indicator_nonneg (fun _ _ => (exp_pos _).le) z)

omit [IsProbabilityMeasure q] in
private theorem miss_dominates (z : ℕ → X) (hz : ε ≤ |reading f n z - cross q f h|) :
    density q h (rate n) n z ≤ miss q f h ε n z := by
  simp only [miss, Pi.add_apply]
  rcases le_abs.mp hz with h₁ | h₂
  · rw [indicator_of_mem (show z ∈ {z | cross q f h + ε ≤ reading f n z} from
      by rw [mem_ofPred]; linarith)]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => (exp_pos _).le) _)
  rw [indicator_of_mem (show z ∈
      {z | cross q (fun x => -f x) h + ε ≤ reading (fun x => -f x) n z} from by
    rw [mem_ofPred, cross_neg, reading_neg]
    linarith)]
  exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => (exp_pos _).le) _)

/-- The cost in log probability of moving a whole vector into a
neighborhood of its covariances with h is at most the squared L² norm
of h, in units of log log n. There is no full-rank assumption. -/
theorem deviation_lower [Finite I] (hf : ∀ i, Bounded q (F i)) (hh : Bounded q h)
    (he : 0 < ε) (hp : cross q h h < a) :
    ∀ᶠ n in atTop, 1 / 2 * exp (-(a * time n)) ≤ (law q).real (box q F h ε n) := by
  classical
  let _ := Fintype.ofFinite I
  let H : Option I → X → ℝ := fun i => i.elim h F
  have hH (i) : Bounded q (H i) := by cases i with
    | none => exact hh
    | some i => exact hf i
  let δ := min ε ((a - cross q h h)/4)
  have hd : 0 < δ := lt_min he (by linarith)
  let U (n : ℕ) (z : ℕ → X) := ∑ i, miss q (H i) h δ n z
  have hi (n : ℕ) : Integrable (U n) (law q) :=
    integrable_finsetSum _ fun i _ => miss_int (hH i) hh _ _
  have ht : Tendsto (fun n => ∫ z, U n z ∂law q) atTop (𝓝 0) := by
    have hl := tendsto_finsetSum Finset.univ (fun i _ => miss_small (hH i) hh hd)
    rw [Finset.sum_const_zero] at hl
    refine hl.congr fun n => ?_
    exact (integral_finsetSum Finset.univ (fun i _ => miss_int (hH i) hh δ n)).symm
  have hu : 2 * (cross q h h + δ) - a < cross q h h := by
    linarith [show δ ≤ (a - cross q h h)/4 from min_le_right ..]
  filter_upwards [ht.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    hh.normalized_limit.eventually_const_le hu, eventually_gt_atTop 0,
    time_top.eventually_gt_atTop 0] with n ht hh' hn hl
  let S := box q F h ε n
  have hm : MeasurableSet S := measurable_box _ (fun i => (hf i).measurable) ..
  let B := exp (a * time n)
  have hb : 0 < B := exp_pos _
  have hle : density q h (rate n) n ≤ fun z => S.indicator (fun _ => B) z + U n z := by
    intro z
    dsimp only
    by_cases hz : z ∈ box q H h δ n
    · have hs : z ∈ S := fun i => (hz (some i)).trans_le (min_le_left ..)
      rw [indicator_of_mem hs, log_density _ _ z hn hl]
      refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_)
        (Finset.sum_nonneg fun i _ => miss_nonneg ..)
      rw [mul_comm a]
      apply mul_le_mul_of_nonneg_left _ hl.le
      have hδ : |reading h n z - cross q h h| < δ := hz none
      linarith [(abs_lt.mp hδ).2]
    change ¬ ∀ i, |reading (H i) n z - cross q (H i) h| < δ at hz
    obtain ⟨i, h₁⟩ := not_forall.mp hz
    refine le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ => hb.le) _) ?_
    exact (miss_dominates z (le_of_not_gt h₁)).trans
      (Finset.single_le_sum (f := fun i => miss q (H i) h δ n z)
        (fun _ _ => miss_nonneg ..) (Finset.mem_univ i))
  have h₀ := (integrable_const (μ := law q) B).indicator hm
  have hs := integral_mono (hh.density_int _ _) (h₀.add (hi n)) hle
  simp only [Pi.add_apply] at hs
  rw [hh.mean_one, integral_add h₀ (hi n), integral_indicator_const _ hm,
    smul_eq_mul] at hs
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ hb]
  change _ ≤ (law q).real S * B
  linarith


omit [MeasurableSpace X] in
theorem total_add (f : X → ℝ) (n k : ℕ) (z : ℕ → X) :
    total f (n+k) z = total f n z + total f k (Blocks.data obs n z) := by
  exact Finset.sum_range_add (fun i => f (z i)) n k

omit [MeasurableSpace X] in
theorem total_past (f : X → ℝ) {z w : ℕ → X} (h : ∀ i < n, z i = w i) :
    total f n z = total f n w :=
  Finset.sum_congr rfl fun _ hi => congrArg f (h _ (Finset.mem_range.mp hi))

omit [IsProbabilityMeasure q] in
theorem density_measurable (q : Measure X) (hf : Measurable f) (t : ℝ) (n : ℕ) :
    Measurable (density q f t n) :=
  ((measurable_const.mul (measurable_total hf n)).sub measurable_const).exp

omit [IsProbabilityMeasure q] in
theorem density_past (q : Measure X) (f : X → ℝ) (t : ℝ) {z w : ℕ → X}
    (h : ∀ i < n, z i = w i) : density q f t n z = density q f t n w := by
  unfold density
  rw [total_past f h]

private theorem indep {g u : (ℕ → X) → ℝ} {k : ℕ} (hg : Measurable g) (hu : Measurable u)
    (he : ∀ z w, (∀ i < n, z i = w i) → g z = g w)
    (hf : ∀ z w, (∀ i < k, z i = w i) → u z = u w) :
    IndepFun g (u ∘ Blocks.data obs n) (law q) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht
  have hm := (Blocks.preserves (iid q) n)
  have h₀ := Gauge.past_future (q := q) (n := n) (k := k) (hg hs) (hu ht)
    (fun x y h => by simp only [mem_preimage, he x y h])
    (fun x y h => by simp only [mem_preimage, hf x y h])
  rw [preimage_comp, hm.measure_preimage (hu ht).nullMeasurableSet]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law q) (_ ∩ _)), ← measureReal_def, h₀,
    ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Changing the density on a longer prefix leaves the probability
of each shorter prefix event unchanged. -/
theorem Bounded.project (hf : Bounded q f) (t : ℝ) {N : ℕ} (hn : n ≤ N)
    {E : Set (ℕ → X)} (hm : MeasurableSet E)
    (he : ∀ x y, (∀ i < n, x i = y i) → (x ∈ E ↔ y ∈ E)) :
    ∫ z in E, density q f t N z ∂law q = ∫ z in E, density q f t n z ∂law q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let g := E.indicator (density q f t n)
  let u := density q f t k
  let T := Blocks.data obs n (X := X)
  have hg : Measurable g := (density_measurable _ hf.measurable ..).indicator hm
  have hu : Measurable u := density_measurable _ hf.measurable ..
  have hi : IndepFun g (u ∘ T) (law q) := by
    apply indep (n := n) (k := k) hg hu
    · intro z w h
      by_cases hz : z ∈ E
      · simp only [g, indicator_of_mem hz, indicator_of_mem ((he z w h).mp hz),
          density_past q f t h]
      simp only [g, indicator_of_notMem hz, indicator_of_notMem (mt (he z w h).mpr hz)]
    exact fun _ _ h => density_past _ _ _ h
  have hT : MeasurePreserving T (law q) (law q) := Blocks.preserves (iid q) n
  have h₁ : ∫ z, (u ∘ T) z ∂law q = 1 := by
    have hd := integral_map (μ := law q) hT.measurable.aemeasurable (f := u)
      hu.aestronglyMeasurable
    rw [hT.map_eq] at hd
    exact hd.symm.trans (hf.mean_one _ _)
  have heq : E.indicator (density q f t (n+k)) = g * (u ∘ T) := by
    ext z
    by_cases hz : z ∈ E
    · simp only [g, u, T, indicator_of_mem hz, Pi.mul_apply, comp_apply, density, total_add,
        Nat.cast_add, ← exp_add]
      congr 1
      ring
    simp [g, hz]
  rw [← integral_indicator hm, heq,
    hi.integral_mul_eq_mul_integral hg.aestronglyMeasurable
      (hu.comp hT.measurable).aestronglyMeasurable, h₁, mul_one]
  exact integral_indicator hm

/-- A time-uniform likelihood-ratio test under the original data law. -/
theorem Bounded.maximal (hf : Bounded q f) (t : ℝ) (N : ℕ) (ha : 0 < a) :
    (law q).real {z | ∃ k ≤ N, a ≤ density q f t k z} ≤ 1 / a := by
  classical
  let E (k : ℕ) := {z | a ≤ density q f t k z} ∩
    ⋂ j, ⋂ (_ : j < k), {z | density q f t j z < a}
  have hm (k) : MeasurableSet (E k) :=
    (measurableSet_le measurable_const (density_measurable _ hf.measurable ..)).inter
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt (density_measurable _ hf.measurable ..) measurable_const)
  have hd : Set.PairwiseDisjoint (↑(Finset.range (N+1))) E := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    simp only [E, mem_inter_iff, mem_ofPred_eq, mem_iInter] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hj.2 i h).not_ge hi.1
    exact (hi.2 j h).not_ge hj.1
  have he (k) (x y : ℕ → X) (h : ∀ i < k, x i = y i) : x ∈ E k ↔ y ∈ E k := by
    simp only [E, mem_inter_iff, mem_ofPred_eq, mem_iInter, density_past q f t h]
    exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
      rw [density_past q f t (fun i hi => h i (hi.trans hj))]
  have hs : {z | ∃ k ≤ N, a ≤ density q f t k z} ⊆ ⋃ i ∈ Finset.range (N+1), E i := by
    rintro z ⟨k,hk,hk'⟩
    have e : ∃ i, a ≤ density q f t i z := ⟨k,hk'⟩
    refine Set.mem_iUnion₂.mpr ⟨Nat.find e, Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.find_min' e hk').trans hk)), Nat.find_spec e, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    exact fun i hi => lt_of_not_ge (Nat.find_min e hi)
  have htot := setIntegral_le_integral (s := ⋃ i ∈ Finset.range (N+1), E i)
    (hf.density_int t N) (ae_of_all _ fun _ => (exp_pos _).le)
  rw [hf.mean_one, integral_biUnion_finset _ (fun i _ => hm i) hd
    (fun i _ => (hf.density_int t N).integrableOn)] at htot
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((le_div_iff₀ ha).mpr ?_)
  rw [measureReal_biUnion_finset hd (fun i _ => hm i) (fun _ _ => measure_ne_top _ _),
    Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans htot
  intro i hi
  rw [hf.project t (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (hm i) (he i),
    ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrable_const a) (hf.density_int _ _).integrableOn
    (hm i) (fun _ h => h.1)

end Rati.SLT.Phase.Stream.LIL
