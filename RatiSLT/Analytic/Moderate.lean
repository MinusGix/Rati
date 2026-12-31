/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Overshoot

/-!
# Crossing a moving iterated-logarithm boundary

Write u = β R for the size of an excursion in energy units. Between
the multiplicity and learning-coefficient scales we have
c log log n ≤ u ≤ C log n. Drift within O(u / log log n) of d u
suffices to classify both strict victories and exact equality.

For a slowly varying u and drift, the step size in energy units
vanishes. Every intermediate value then recurs, including all fixed
log odds, whenever both signs of arbitrarily large excursions recur.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {f h : X → ℝ} {n : ℕ} {a c ε : ℝ}


variable {b u G y x : ℕ → ℝ} {d σ : ℝ}

/-- A change over one date vanishes on the unscaled energy axis. -/
def Slow (u : ℕ → ℝ) :=
  Tendsto (fun n => u (n+1) - u n) atTop (𝓝 0)

theorem Slow.of_limit {a : ℝ} (h : Tendsto u atTop (𝓝 a)) : Slow u := by
  simpa only [Slow, comp_apply, sub_self] using
    (h.comp (tendsto_add_atTop_nat 1)).sub h

theorem Slow.add (hx : Slow x) (hy : Slow y) : Slow (fun n => x n + y n) := by
  have hh := (show Tendsto _ _ _ from hx).add hy
  rw [zero_add] at hh
  exact hh.congr fun _ => by ring

theorem Slow.sub (hx : Slow x) (hy : Slow y) : Slow (fun n => x n - y n) := by
  have hh := (show Tendsto _ _ _ from hx).sub hy
  rw [sub_zero] at hh
  exact hh.congr fun _ => by ring

theorem Slow.scale (hx : Slow x) (a : ℝ) : Slow (fun n => a * x n) := by
  have hh := (show Tendsto _ _ _ from hx).const_mul a
  rw [mul_zero] at hh
  exact hh.congr fun _ => by ring

theorem Slow.congr (hx : Slow x) (he : x =ᶠ[atTop] y) : Slow y := by
  unfold Slow at *
  apply hx.congr'
  filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he] with n hn hn'
  rw [hn, hn']

/-- The bounds hold once log n and log log n are positive. -/
structure Moderate (b : ℕ → ℝ) : Prop where
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * time n ≤ b n * radius n
  upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, b n * radius n ≤ C * log n
  slow : Slow (fun n => b n * radius n)

theorem log_step :
    ∀ᶠ n : ℕ in atTop, 0 ≤ log (n+1:ℕ) - log n ∧ log (n+1:ℕ) - log n ≤ 1 / n := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  constructor
  · exact sub_nonneg.mpr (log_le_log hp (by push_cast; linarith))
  rw [← log_div (by positivity) hp.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

theorem time_step :
    ∀ᶠ n in atTop, 0 ≤ time (n+1) - time n ∧ time (n+1) - time n ≤ 1 / n := by
  filter_upwards [log_step, Profile.log_top.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with n hn hl hp
  refine ⟨sub_nonneg.mpr (time_mono hp (Nat.le_succ n)), ?_⟩
  have hu : 0 < log n := one_pos.trans_le hl
  have hv : 0 < log (n+1:ℕ) := by linarith [hn.1]
  rw [time, time, ← log_div hv.ne' hu.ne']
  refine (log_le_sub_one_of_pos (div_pos hv hu)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hu]
  linarith only [hn.2, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 1 / (n:ℝ) by positivity)]

theorem slow_log : Slow (fun n : ℕ => log n) :=
  squeeze_zero' (log_step.mono fun _ h => h.1) (log_step.mono fun _ h => h.2)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

theorem slow_time : Slow time :=
  squeeze_zero' (time_step.mono fun _ h => h.1) (time_step.mono fun _ h => h.2)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

private theorem time_le_log : ∀ᶠ n in atTop, time n ≤ log n :=
  (Profile.log_top.eventually_gt_atTop 0).mono fun _ h =>
    (log_le_sub_one_of_pos h).trans (by linarith)

theorem radius_step : ∀ᶠ n in atTop, |radius (n+1) - radius n| ≤ 3 := by
  filter_upwards [time_step, time_le_log, time_top.eventually_gt_atTop 0,
    eventually_gt_atTop 1] with n hn hu ht hp
  have hh := radius_mono hp ht (Nat.le_succ n)
  have hv := ht.trans_le (time_mono hp (Nat.le_succ n))
  have h : time n ≤ (n:ℝ) := hu.trans ((log_le_sub_one_of_pos (by positivity)).trans (by linarith))
  have hl : time n ≤ radius n := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hh), sub_le_iff_le_add]
  refine le_of_sq_le_sq ?_ (by linarith)
  have he := (le_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp hn.2
  have hd : 1 / (n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hp.le)
  have h₀ : radius n ^ 2 = 2 * time n * n := sq_sqrt (by positivity)
  rw [radius, sq_sqrt (by positivity), Nat.cast_succ]
  change 2 * time (n+1) * _ ≤ _
  linarith only [he, h₀, hn.2, hd, hl, ht]

namespace Moderate

variable (hb : Moderate b)
include hb

theorem grows : Tendsto (fun n => b n * radius n) atTop atTop := by
  obtain ⟨c,hc,he⟩ := hb.lower
  exact tendsto_atTop_mono' _ he (time_top.const_mul_atTop hc)

theorem positive : ∀ᶠ n in atTop, 0 < b n :=
  (hb.grows.eventually_gt_atTop 0).mono fun _ h => pos_of_mul_pos_left h (sqrt_nonneg _)

theorem effective : Tendsto (fun n : ℕ => n * b n) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hb.grows
  filter_upwards [hb.positive, rate_zero.eventually_le_const zero_lt_one,
    eventually_gt_atTop 0] with n hp hn hn'
  rw [rate, div_le_iff₀ (by positivity), one_mul] at hn
  rw [mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left hn hp.le

theorem bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, b n ≤ C * log n / √n := by
  obtain ⟨C,hC,he⟩ := hb.upper
  refine ⟨C,hC,?_⟩
  filter_upwards [he, time_top.eventually_ge_atTop 0, height_top.eventually_ge_atTop 1,
    hb.positive, eventually_gt_atTop 0] with n hn ht hh hp hn'
  rw [le_div_iff₀ (by positivity)]
  rw [radius_eq ht] at hn
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hh) hp.le).trans hn

theorem zero : Tendsto b atTop (𝓝 0) := by
  obtain ⟨C,_,he⟩ := hb.bound
  have hh := (logpow_div_sqrt 1).const_mul C
  simp only [pow_one, mul_zero, ← mul_div_assoc] at hh
  exact squeeze_zero' (hb.positive.mono fun _ h => h.le) he hh

theorem cool : Tendsto (fun n => b n * time n) atTop (𝓝 0) := by
  obtain ⟨C,_,he⟩ := hb.bound
  have hh := (logpow_div_sqrt 2).const_mul C
  rw [mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [he, time_le_log, time_top.eventually_gt_atTop 0, hb.positive]
    with n hn ht hp hv
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul hn ht hp.le (hv.le.trans hn)).trans_eq (by ring)

theorem cube : Tendsto (fun n : ℕ => b n^3 * n) atTop (𝓝 0) := by
  obtain ⟨C,_,he⟩ := hb.bound
  have hh := (logpow_div_sqrt 3).const_mul (C^3)
  rw [mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [he, hb.positive, eventually_gt_atTop 0] with n hn hp hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hn 3)
    (Nat.cast_nonneg n)).trans_eq ?_
  field_simp
  ring_nf
  simp [sq_sqrt (Nat.cast_nonneg n), mul_comm]

theorem change : Tendsto (fun n => (b (n+1) - b n) * radius n) atTop (𝓝 0) := by
  have hh := ((hb.zero.comp (tendsto_add_atTop_nat 1)).abs.mul_const 3)
  simp only [comp_apply, abs_zero, zero_mul] at hh
  have hu : Tendsto (fun n => b (n+1) * (radius (n+1) - radius n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [radius_step] with n hn
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  have he := (show Tendsto _ _ _ from hb.slow).sub hu
  rw [sub_zero] at he
  exact he.congr fun _ => by ring

end Moderate

/-- Upper excursions are bounded by σ. When σ is positive there are
overshoots at both endpoints of every prescribed size in the finer units. -/
structure Extremes (y : ℕ → ℝ) (σ : ℝ) : Prop where
  upper : ∀ a : ℝ, σ < a → ∀ᶠ n in atTop, |y n| < a
  high : 0 < σ → ∀ K : ℝ, ∃ᶠ n in atTop, K < time n * (y n - σ)
  low : 0 < σ → ∀ K : ℝ, ∃ᶠ n in atTop, K < time n * (-y n - σ)

theorem Extremes.neg (hy : Extremes y σ) : Extremes (-y) σ := by
  constructor
  · simpa only [Pi.neg_apply, abs_neg] using hy.upper
  · exact hy.low
  simpa only [Pi.neg_apply, neg_neg] using hy.high

private theorem cube_bound (hf : Score q f) (h₃ : MemLp f 3 q) :
    ∀ᵐ z ∂law q, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |f (z n)| ^ 3 ≤ C * n := by
  let Y (i : ℕ) (z : ℕ → X) := |f (z i)|^3
  have hm : Measurable (fun x => |f x|^3) := hf.measurable.abs.pow_const _
  have hd (i : ℕ) : IdentDistrib (Y i) (fun x => |f x|^3) (law q) q := (coord q i).comp hm
  have h := strong_law_ae_real Y ((hd 0).integrable_iff.mpr (Spline.third_integrable h₃))
    (fun _ _ h => ((iid q).indep.indepFun h).comp hm hm)
    (fun i => (hd i).trans (hd 0).symm)
  let C := Spline.third q f + 1
  have hh : ∫ z, Y 0 z ∂law q < C := by
    rw [(hd 0).integral_eq]
    exact lt_add_one _
  filter_upwards [h] with z hz
  refine ⟨2*C, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hz.eventually_le_const hh),
    eventually_gt_atTop 0] with n hn hp
  have hc : 0 < C := by unfold C; have := Spline.third_nonneg q f; positivity
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < (n+1:ℕ))).mp hn
  refine le_trans ?_ (hu.trans ?_)
  · exact Finset.single_le_sum (f := fun i => |f (z i)|^3) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  push_cast
  nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hp]

omit [MeasurableSpace X] in
theorem Moderate.slow_sum (hb : Moderate b) {z : ℕ → X}
    (hy : Extremes (fun n => reading f n z) σ)
    (hc : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |f (z n)| ^ 3 ≤ C * n) :
    Slow (fun n => b n * total f n z) := by
  obtain ⟨C, he⟩ := hc
  have hsum : Tendsto (fun n => (b (n+1) - b n) * total f n z) atTop (𝓝 0) := by
    have ht := hb.change.abs.mul_const (σ+1)
    rw [abs_zero, zero_mul] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hy.upper _ (lt_add_one _), time_top.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with n hn ht hp
    have hr := radius_pos hp ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [reading, abs_div, abs_of_pos hr] at hn
    rw [mul_comm]
    exact ((div_lt_iff₀ hr).mp hn).le
  have hinc' : Tendsto (fun n => b (n+1) * f (z n)) atTop (𝓝 0) := by
    have ht := (hb.cube.comp (tendsto_add_atTop_nat 1)).mul_const C
    rw [zero_mul] at ht
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hb.positive, he,
      ht.eventually_lt_const (pow_pos hε 3), eventually_gt_atTop 0] with n hn hu hh hp
    rw [Real.dist_eq, sub_zero]
    apply lt_of_not_ge fun h => hh.not_ge ?_
    have h₀ := pow_le_pow_left₀ hε.le h 3
    rw [abs_mul, abs_of_pos hn, mul_pow] at h₀
    have hC := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ |f (z n)|^3).trans hu)
      (by positivity : (0:ℝ) < n)
    have hv := hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ n)) hC)
    simp only [comp_apply]
    linarith only [h₀, mul_le_mul_of_nonneg_left hv (pow_nonneg hn.le 3)]
  have ht := hsum.add hinc'
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  simp only [total_succ, Pi.add_apply, comp_apply, obs]
  ring

/-- One event, simultaneously for all schedules in this range. -/
theorem iid_extremes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → X}
    (hiid : IsIIDSample q Xs P) (hf : Score q f) (hf₃ : MemLp f 3 q) :
    ∀ᵐ ω ∂P, Extremes (fun n => reading f n (fun i => Xs i ω)) √(cross q f f) ∧
      ∀ b : ℕ → ℝ, Moderate b → Slow (fun n => b n * total f n (fun i => Xs i ω)) := by
  let σ := √(cross q f f)
  have hu : ∀ᵐ z ∂law q, ∀ a : ℝ, σ < a → ∀ᶠ n in atTop, |reading f n z| < a := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ =>
      hf.upper (a := σ + 1/(k+1)) (lt_add_of_pos_right _ (by positivity))] with z hz a ha
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    exact (hz k).mono fun n hn => hn.trans (by linarith)
  have hv : ∀ᵐ ω ∂P, 0 < σ → ∀ K : ℝ,
      (∃ᶠ n in atTop, K < time n * (reading f n (fun i => Xs i ω) - σ)) ∧
      (∃ᶠ n in atTop, K < time n * (-reading f n (fun i => Xs i ω) - σ)) :=
    ae_all_iff.mpr fun h => iid_overshoot hiid hf hf₃ (sqrt_pos.mp h)
  filter_upwards [hv, (preserving hiid).quasiMeasurePreserving.ae (hu.and (cube_bound hf hf₃))]
    with ω hω he
  have hh : Extremes (fun n => reading f n (fun i => Xs i ω)) σ :=
    ⟨he.1, fun h K => (hω h K).1, fun h K => (hω h K).2⟩
  exact ⟨hh, fun _ hb => hb.slow_sum hh he.2⟩

/-- Drift in units of the stochastic radius, to an accuracy of order
one over the iterated logarithm. No sign condition on d. -/
structure Drift (b G : ℕ → ℝ) (d : ℝ) : Prop where
  window : ∃ M : ℝ, ∀ᶠ n in atTop, |time n * (G n / (b n * radius n) - d)| ≤ M
  slow : Slow G

theorem Drift.of_limit {r : ℝ}
    (ht : Tendsto (fun n => time n * (G n / (b n * radius n) - d)) atTop (𝓝 r))
    (hs : Slow G) : Drift b G d :=
  ⟨⟨_, ht.abs.eventually_le_const (lt_add_one _)⟩, hs⟩

theorem Drift.neg (h : Drift b G d) : Drift b (-G) (-d) := by
  obtain ⟨M, he⟩ := h.window
  refine ⟨⟨M, ?_⟩, ?_⟩
  · filter_upwards [he] with n hn
    rw [Pi.neg_apply, neg_div, neg_sub_neg, ← neg_sub, mul_neg, abs_neg]
    exact hn
  change Slow (fun n => -G n)
  simpa only [neg_one_mul] using h.slow.scale (-1)

theorem Drift.limit (h : Drift b G d) :
    Tendsto (fun n => G n / (b n * radius n)) atTop (𝓝 d) := by
  obtain ⟨M, he⟩ := h.window
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := M)).div_atTop time_top))
  filter_upwards [he, time_top.eventually_gt_atTop 0] with n hn ht
  rwa [Real.norm_eq_abs, le_div_iff₀ ht, mul_comm, ← abs_of_pos ht, ← abs_mul]

/-- The stochastic term enters with the minus sign of a log-likelihood.
The error is *unscaled* and may be random. -/
def Follows (b G y x : ℕ → ℝ) : Prop :=
  Tendsto (fun n => x n - (G n - b n * radius n * y n)) atTop (𝓝 0)

theorem Follows.neg (h : Follows b G y x) : Follows b (-G) (-y) (-x) := by
  unfold Follows at *
  have ht := h.neg
  rw [neg_zero] at ht
  exact ht.congr fun _ => by simp only [Pi.neg_apply]; ring

namespace Extremes

variable (hy : Extremes y σ) (hb : Moderate b) (hg : Drift b G d)
    (hx : Follows b G y x)
include hy hb hg hx

theorem permanent (hd : σ < d) : Tendsto x atTop atTop := by
  obtain ⟨a, ha, had⟩ := exists_between hd
  have ht := hg.limit.sub_const a
  have hh := hb.grows.atTop_mul_pos (sub_pos.mpr had) ht
  have hu : Tendsto (fun n => G n - b n * radius n * y n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hh
    filter_upwards [hb.grows.eventually_gt_atTop 0, hy.upper a ha] with n hn he
    rw [mul_sub, mul_div_cancel₀ _ hn.ne']
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (abs_lt.mp he).2.le hn.le) _
  exact (hu.atTop_add hx).congr fun _ => by ring

theorem reversal (hσ : 0 < σ) (hd : d ≤ σ) (A : ℝ) :
    ∃ᶠ n in atTop, x n < -A := by
  obtain ⟨M,hM⟩ := hg.window
  obtain ⟨c,hc,he⟩ := hb.lower
  have hu := hy.high hσ (M + (|A|+1)/c)
  have ht := (show Tendsto _ _ _ from hx).eventually_lt_const zero_lt_one
  refine (hu.and_eventually (hM.and (he.and (ht.and
    ((time_top.eventually_gt_atTop 0).and (hb.grows.eventually_gt_atTop 0)))))).mono ?_
  rintro n ⟨hn,hm,hb',hx',hp,hv⟩
  have h : (|A|+1)/c < time n * (y n - G n / (b n * radius n)) := by
    linarith only [hn, (abs_le.mp hm).2, mul_le_mul_of_nonneg_left hd hp.le]
  have hw : 0 ≤ y n - G n / (b n * radius n) :=
    (pos_of_mul_pos_right (lt_trans (by positivity) h) hp.le).le
  have hh := ((div_lt_iff₀ hc).mp h).trans_le (show _ ≤
      b n * radius n * (y n - G n / (b n * radius n)) by
    rw [mul_right_comm, mul_comm (time n), mul_comm _ (y n - _)]
    nlinarith only [mul_le_mul_of_nonneg_right hb' hw])
  rw [mul_sub, mul_div_cancel₀ _ hv.ne'] at hh
  linarith only [hh, hx', le_abs_self A]

/-- Equality is on the recurrent side for either sign. -/
theorem permanent_iff (hσ : 0 < σ) : Tendsto x atTop atTop ↔ σ < d := by
  refine ⟨fun h => lt_of_not_ge fun hd => ?_, hy.permanent hb hg hx⟩
  obtain ⟨n,hn,hm⟩ := ((hy.reversal hb hg hx hσ hd 0).and_eventually
    (h.eventually_ge_atTop 0)).exists
  linarith

theorem both (hσ : 0 < σ) (hd : |d| ≤ σ) (A : ℝ) :
    (∃ᶠ n in atTop, x n < -A) ∧ (∃ᶠ n in atTop, A < x n) := by
  refine ⟨hy.reversal hb hg hx hσ (abs_le.mp hd).2 A, ?_⟩
  exact (hy.neg.reversal hb hg.neg hx.neg hσ (neg_le.mpr (abs_le.mp hd).1) A).mono
    fun _ => neg_lt_neg_iff.mp

end Extremes

/-- A discrete intermediate-value theorem. Successive differences may have
either sign. There is no monotonicity assumption on the path. -/
theorem Slow.between (h : Slow x) (r : ℝ)
    (hl : ∃ᶠ n in atTop, x n < r) (hu' : ∃ᶠ n in atTop, r < x n) :
    MapClusterPt r atTop x := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp hs
  by_contra hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp <|
    (not_frequently.mp hp).and ((show Tendsto _ _ _ from h).eventually_lt_const hε)
  obtain ⟨n,hn,hx⟩ := frequently_atTop.mp hl N
  obtain ⟨m,hm,hy⟩ := frequently_atTop.mp hu' n
  refine hy.not_ge (le_of_lt ?_)
  clear hy
  induction m, hm using Nat.le_induction with
  | base => exact hx
  | succ m hm ih =>
    have he' := hN m (hn.trans hm)
    by_contra! ht
    apply he'.1
    apply hu
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ih)]
    linarith only [he'.2, ht]

theorem Slow.recurrent (h : Slow x)
    (he : ∀ A : ℝ, (∃ᶠ n in atTop, x n < -A) ∧ (∃ᶠ n in atTop, A < x n)) (r : ℝ) :
    MapClusterPt r atTop x :=
  h.between r (by simpa only [neg_neg] using (he (-r)).1) (he r).2

end Rati.SLT.Phase.Stream.LIL
