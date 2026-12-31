/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.BoundedLaw
import RatiSLT.Analytic.IteratedLog

/-!
# The iterated logarithm at finite second moments

For each centered square-integrable statistic, the subadditive
estimate bounds the normalized walk by a universal multiple of
its standard deviation. Apply this rough estimate to the discarded
tail of a bounded approximation. The sharp upper and recurrence laws
pass to the original statistics, including singular covariance matrices.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {f h : X → ℝ} {n : ℕ} {a b c ε : ℝ}

private def gauge (hf : Measurable f) : Gauge X where
  good n r := {z | |total f n z| ≤ r}
  measurable n _ := measurableSet_le (measurable_total hf n).abs measurable_const
  past n r _ _ h := by simp only [mem_ofPred_eq, total_past f h]
  mono _ _ _ h _ he := le_trans he h
  reverse m n h r z hz hy := by
    change |total f n z| ≤ r at hz
    change |total f (n-m) (Blocks.data obs m z)| ≤ r at hy
    have he := total_add f m (n-m) z
    rw [Nat.add_sub_of_le h] at he
    change |total f m z| ≤ 2*r
    rw [show total f m z = _ from eq_sub_of_add_eq he.symm]
    exact (abs_sub _ _).trans (by linarith)

private theorem subadditive (hf : Measurable f) : (gauge hf).Subadditive where
  zero r hr z := by change |total f 0 z| ≤ r; simpa [total] using hr
  append := by
    intro m n a b z h hz hy
    have he := total_add f m (n-m) z
    rw [Nat.add_sub_of_le h] at he
    change |total f n z| ≤ a+b
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add hz hy)

/-- Distribution of a single observation on the canonical stream. -/
theorem coord (q : Measure X) [IsProbabilityMeasure q] (i : ℕ) :
    IdentDistrib (obs i) id (law q) q :=
  ⟨((iid q).measurePreserving i).measurable.aemeasurable, measurable_id.aemeasurable,
    ((iid q).measurePreserving i).map_eq.trans Measure.map_id.symm⟩

theorem Score.total_score (hf : Score q f) (n : ℕ) : Score (law q) (total f n) := by
  refine ⟨measurable_total hf.measurable _, memLp_finsetSum _
    (fun i _ => hf.second.comp_measurePreserving ((iid q).measurePreserving i)), ?_⟩
  unfold LIL.total
  have hh (i : ℕ) : IdentDistrib (f ∘ obs i) f (law q) q := (coord q i).comp hf.measurable
  have he (i : ℕ) : ∫ z, f (z i) ∂law q = 0 := (hh i).integral_eq.trans hf.zero
  have hi (i : ℕ) : Integrable (fun z : ℕ → X => f (z i)) (law q) :=
    (hh i).integrable_iff.mpr hf.integrable
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_eq_zero (fun i _ => he i)

omit [IsProbabilityMeasure q] in
theorem Score.variance (hf : Score q f) : Var[f; q] = cross q f f :=
  (variance_of_integral_eq_zero hf.measurable.aemeasurable hf.zero).trans (cross_self ..).symm

theorem Score.sum_variance (hf : Score q f) (n : ℕ) :
    Var[LIL.total f n; law q] = n * cross q f f := by
  let Y := fun i => f ∘ obs i
  have hh (i : ℕ) : IdentDistrib (Y i) f (law q) q := (coord q i).comp hf.measurable
  have h : Var[∑ i ∈ Finset.range n, Y i; law q] =
      ∑ i ∈ Finset.range n, Var[Y i; law q] :=
    IndepFun.variance_sum
      (fun i _ => hf.second.comp_measurePreserving ((iid q).measurePreserving i))
      (fun _ _ _ _ h => ((iid q).indep.indepFun h).comp hf.measurable hf.measurable)
  have he : LIL.total f n = ∑ i ∈ Finset.range n, Y i := by
    ext z
    rw [Finset.sum_apply]
    rfl
  rw [he, h]
  simp only [fun i => (hh i).variance_eq, hf.variance, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem Score.chebyshev (hf : Score q f) (n : ℕ) (ha : 0 < a) :
    (law q).real {z | ¬ |total f n z| ≤ a} ≤ n * cross q f f / a ^ 2 := by
  have h := hf.total_score n
  have he := meas_ge_le_variance_div_sq h.second ha
  rw [h.zero, hf.sum_variance] at he
  have hs : {z | ¬ |total f n z| ≤ a} ⊆ {z | a ≤ |total f n z - 0|} :=
    fun _ hz => by simpa using (lt_of_not_ge hz).le
  exact (measureReal_mono hs).trans (ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (cross_nonneg ..)) (sq_nonneg _)) he)

/-- Ottaviani's inequality at the variance scale. The bound applies to
one whole stretch of increments starting at a deterministic date. -/
theorem Score.maximal (hf : Score q f) (ha : 0 < a) (hn : n * cross q f f / a ^ 2 ≤ 1 / 2) :
    (law q).real {z | ¬ ∀ k ≤ n, |total f k z| ≤ 2 * a} ≤ 2 * (n * cross q f f / a ^ 2) := by
  have h (k) (hk : k ≤ n) : (law q).real ((gauge hf.measurable).good k a)ᶜ ≤ 1 / 2 := by
    refine (hf.chebyshev k ha).trans (le_trans ?_ hn)
    have := cross_nonneg q f
    gcongr
  exact ((gauge hf.measurable).maximal h).trans
    (mul_le_mul_of_nonneg_left (hf.chebyshev n ha) zero_le_two)

private theorem quantile (hf : Score q f) (hv : cross q f f < 1) (n : ℕ) :
    (law q).real ((gauge hf.measurable).good n (4 * √n))ᶜ ≤ 1/8 := by
  by_cases hn : n = 0
  · simp [hn, gauge, total]
  have h := hf.total_score n
  have hp : 0 < 4 * √(n:ℝ) := by positivity
  have he := meas_ge_le_variance_div_sq h.second hp
  rw [h.zero, hf.sum_variance, mul_pow, sq_sqrt (Nat.cast_nonneg _)] at he
  have ha : ((gauge hf.measurable).good n (4 * √n))ᶜ ⊆
      {z | 4 * √n ≤ |total f n z - 0|} := by
    intro z hz
    rw [mem_ofPred, sub_zero]
    exact le_of_not_ge hz
  refine (measureReal_mono ha (measure_ne_top _ _)).trans ?_
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (he.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr (by
      nlinarith [show (0 : ℝ) < n by positivity]))))

/-- A rough bound with an absolute constant. The purpose is to make
the cost of removing a small tail vanish with its L² norm. -/
theorem Score.coarse (hf : Score q f) (hv : cross q f f < 1) :
    ∀ᵐ z ∂law q, ∀ᶠ n in atTop, |reading f n z| ≤ 200 := by
  let Y (i : ℕ) (z : ℕ → X) := f (z i) ^ 2
  have hm : Measurable (fun x => f x ^ 2) := hf.measurable.pow_const _
  have hd (i : ℕ) : IdentDistrib (Y i) (fun x => f x ^ 2) (law q) q := (coord q i).comp hm
  have h := strong_law_ae_real Y ((hd 0).integrable_iff.mpr hf.second.integrable_sq)
    (fun _ _ h => ((iid q).indep.indepFun h).comp hm hm)
    (fun i => (hd i).trans (hd 0).symm)
  have he : ∫ z, Y 0 z ∂law q = cross q f f := (hd 0).integral_eq.trans (cross_self ..).symm
  rw [he] at h
  have hs : ∀ᵐ z ∂law q, ∃ U : ℕ → ℝ, (∀ j, 0 ≤ U j) ∧
      (∀ j, Blocks.data obs j z ∈ (gauge hf.measurable).good 1 (√(U j))) ∧
      ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, U i) ≤ (2:ℝ) * n := by
    filter_upwards [h] with z hz
    refine ⟨fun i => Y i z, fun _ => sq_nonneg _, fun i => ?_, ?_⟩
    · simp [gauge, total, Blocks.data, obs, Y, sqrt_sq_eq_abs]
    filter_upwards [hz.eventually_le_const (show cross q f f < 2 by linarith),
      eventually_gt_atTop 0] with n hn hp
    exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hn
  have h₀ := Gauge.iterated_log_bound (subadditive hf.measurable) (by norm_num : (0:ℝ) < 4)
    (quantile hf hv) (by norm_num : (0:ℝ) < 2) hs
  filter_upwards [h₀] with z hz
  filter_upwards [hz, time_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn ht hp
  rw [reading, abs_div, abs_of_pos (radius_pos hp ht), div_le_iff₀ (radius_pos hp ht)]
  refine le_trans hn ?_
  change √(24 * (12 * 4 + 2/4)^2 * time n * n) ≤ 200 * √(2 * time n * n)
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)]


theorem Score.small (hf : Score q f) (ha : 0 < a) (hv : cross q f f < a ^ 2) :
    ∀ᵐ z ∂law q, ∀ᶠ n in atTop, |reading f n z| ≤ a * 200 := by
  have h : cross q (fun x => a⁻¹ * f x) (fun x => a⁻¹ * f x) < 1 := by
    rw [cross_scale, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hv
  filter_upwards [(hf.scale _).coarse h] with z hz
  filter_upwards [hz] with n hn
  rwa [reading_scale, abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha] at hn

private def cut (f : X → ℝ) (n : ℕ) : X → ℝ :=
  {x | |f x| ≤ n}.indicator f

def approx (q : Measure X) (f : X → ℝ) (n : ℕ) (x : X) :=
  cut f n x - ∫ y, cut f n y ∂q

omit [MeasurableSpace X] in
private theorem cut_le (f : X → ℝ) (n : ℕ) (x : X) : |cut f n x| ≤ |f x| ∧ |cut f n x| ≤ n := by
  unfold cut
  by_cases h : |f x| ≤ n
  · rw [indicator_of_mem (show x ∈ {x | |f x| ≤ n} from h)]
    exact ⟨le_rfl, h⟩
  rw [indicator_of_notMem (show x ∉ {x | |f x| ≤ n} from h), abs_zero]
  exact ⟨abs_nonneg _, Nat.cast_nonneg _⟩

omit [IsProbabilityMeasure q] in
private theorem cut_meas (hf : Measurable f) (n : ℕ) : Measurable (cut f n) :=
  hf.indicator (measurableSet_le hf.abs measurable_const)

theorem Score.approx (hf : Score q f) (n : ℕ) : Bounded q (LIL.approx q f n) := by
  let c := ∫ y, cut f n y ∂q
  have hm := cut_meas hf.measurable n
  have hi : Integrable (cut f n) q := hf.integrable.mono hm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [norm_eq_abs] using (cut_le f n x).1)
  have hb (x : X) : |LIL.approx q f n x| ≤ n + |c| :=
    (abs_sub _ _).trans (add_le_add_left (cut_le f n x).2 _)
  have hm' : Measurable (LIL.approx q f n) := hm.sub measurable_const
  refine ⟨⟨hm', MemLp.of_bound hm'.aestronglyMeasurable (n + |c|)
    (ae_of_all _ fun x => ?_), ?_⟩, _, hb⟩
  · rw [norm_eq_abs]
    exact hb x
  unfold LIL.approx
  rw [integral_sub hi (integrable_const _)]
  simp

theorem Score.approx_limit (hf : Score q f) (x : X) :
    Tendsto (fun n => LIL.approx q f n x) atTop (𝓝 (f x)) := by
  have he (x : X) : Tendsto (fun n => cut f n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |f x|] with n hn
    exact (indicator_of_mem (show x ∈ {x | |f x| ≤ n} from hn) _).symm
  have ht : Tendsto (fun n => ∫ y, cut f n y ∂q) atTop (𝓝 (∫ y, f y ∂q)) :=
    tendsto_integral_of_dominated_convergence (fun y => |f y|)
      (fun n => (cut_meas hf.measurable _).aestronglyMeasurable) hf.integrable.abs
      (fun n => ae_of_all _ fun y => by rw [norm_eq_abs]; exact (cut_le f n y).1)
      (ae_of_all _ he)
  rw [hf.zero] at ht
  simpa only [LIL.approx, sub_zero] using (he x).sub ht

private def majorant (q : Measure X) (f : X → ℝ) (x : X) := |f x| + ∫ y, |f y| ∂q

private theorem majorant_L2 (hf : Score q f) : MemLp (majorant q f) 2 q := by
  have h : MemLp (fun x => |f x|) 2 q := by simpa only [norm_eq_abs] using hf.second.norm
  exact h.add (memLp_const _)

private theorem approx_le (hf : Score q f) (n : ℕ) (x : X) :
    |approx q f n x| ≤ majorant q f x := by
  refine (abs_sub _ _).trans (add_le_add (cut_le f n x).1 ?_)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hf.integrable.abs
    (ae_of_all _ fun y => by rw [norm_eq_abs]; exact (cut_le f n y).1))

theorem approx_cross (hf : Score q f) (hh : Score q h) :
    Tendsto (fun n => cross q (approx q f n) (approx q h n)) atTop (𝓝 (cross q f h)) := by
  refine tendsto_integral_of_dominated_convergence (majorant q f * majorant q h)
    (fun n => ((hf.approx n).measurable.mul (hh.approx n).measurable).aestronglyMeasurable)
    ((majorant_L2 hf).integrable_mul (majorant_L2 hh))
    (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => (hf.approx_limit x).mul (hh.approx_limit x))
  rw [norm_eq_abs, abs_mul]
  exact mul_le_mul (approx_le hf n x) (approx_le hh n x) (abs_nonneg _)
    ((abs_nonneg _).trans (approx_le hf n x))

theorem approx_error (hf : Score q f) :
    Tendsto (fun n => cross q (f - approx q f n) (f - approx q f n)) atTop (𝓝 0) := by
  have h : MemLp (fun x => |f x|) 2 q := by simpa only [norm_eq_abs] using hf.second.norm
  have hd := (h.add (majorant_L2 hf)).integrable_sq
  simp only [cross_self, Pi.sub_apply]
  nth_rw 1 [← integral_zero X ℝ (μ := q)]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hf.measurable.sub (hf.approx n).measurable).pow_const _).aestronglyMeasurable)
    hd (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((abs_sub _ _).trans
      ((add_le_add le_rfl (approx_le hf n x)).trans (le_abs_self _)))
  simpa using ((tendsto_const_nhds (x := f x)).sub (hf.approx_limit x)).pow 2


theorem Score.sub (hf : Score q f) (hh : Score q h) : Score q (f-h) := by
  refine ⟨hf.measurable.sub hh.measurable, hf.second.sub hh.second, ?_⟩
  simp only [Pi.sub_apply, integral_sub hf.integrable hh.integrable, hf.zero, hh.zero, sub_zero]

omit [MeasurableSpace X] in
theorem reading_sub (f h : X → ℝ) (n : ℕ) (z : ℕ → X) :
    reading (f-h) n z = reading f n z - reading h n z := by
  simp only [reading, total, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]

/-- A deterministic truncation works for all sufficiently late dates
on almost every trajectory. -/
theorem approximate (hf : Score q f) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᵐ z ∂law q, ∀ᶠ n in atTop,
      |reading f n z - reading (approx q f k) n z| ≤ ε := by
  have hp : 0 < ε / 200 := by positivity
  filter_upwards [(approx_error hf).eventually_lt_const (sq_pos_of_pos hp)] with k hk
  have hh := (hf.sub (hf.approx k).toScore).small hp hk
  simpa only [reading_sub, div_mul_cancel₀ _ (by norm_num : (200:ℝ) ≠ 0)] using hh

/-- Sharp upper bound for arbitrary finite-variance scores. -/
theorem Score.upper (hf : Score q f) (ha : √(cross q f f) < a) :
    ∀ᵐ z ∂law q, ∀ᶠ n in atTop, |reading f n z| < a := by
  obtain ⟨b, hb, hb'⟩ := exists_between ha
  have hp := (sqrt_nonneg _).trans_lt hb
  obtain ⟨k, hk, h⟩ := ((approximate hf (sub_pos.mpr hb')).and
    ((approx_cross hf hf).eventually_lt_const ((sqrt_lt' hp).mp hb))).exists
  filter_upwards [hk, (hf.approx k).absolute hp h] with z hz hu
  filter_upwards [hz, hu] with n hn hm
  linarith only [hn, hm, abs_sub_abs_le_abs_sub (reading f n z) (reading (LIL.approx q f k) n z)]

variable {F : I → X → ℝ}

/-- The lower bound is joint in any finite number of statistics on
the same data. Each of the scores and the tilting direction need only
be square integrable. -/
theorem visits [Finite I] (hf : ∀ i, Score q (F i)) (hh : Score q h)
    (hv : cross q h h < 1) (he : 0 < ε) :
    ∀ᵐ z ∂law q, ∃ᶠ n in atTop, z ∈ box q F h ε n := by
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨k, hk, hu, hd⟩ := (((approx_cross hh hh).eventually_lt_const hv).and
    ((eventually_all.mpr fun i => approximate (hf i) hp).and
      (eventually_all.mpr fun i => (Metric.tendsto_nhds.mp (approx_cross (hf i) hh) _ hp)))).exists
  have hr := recurrent (fun i => (hf i).approx k) (hh.approx k) hk hp
  filter_upwards [hr, ae_all_iff.mpr hu] with z hz hw
  refine hz.mp ?_
  filter_upwards [eventually_all.mpr hw] with n hn he' i
  have hi := he' i
  have hi' := hd i
  rw [Real.dist_eq] at hi'
  exact abs_lt.mpr (by
    constructor <;> linarith only [(abs_le.mp (hn i)).1, (abs_le.mp (hn i)).2,
      (abs_lt.mp hi).1, (abs_lt.mp hi).2, (abs_lt.mp hi').1, (abs_lt.mp hi').2])

def vector (F : I → X → ℝ) (z : ℕ → X) (n : ℕ) (i : I) := reading (F i) n z

/-- Interior tilts give cluster points. The event is simultaneous over
all precisions. -/
theorem cluster [Finite I] (hf : ∀ i, Score q (F i)) (hh : Score q h)
    (hv : cross q h h < 1) :
    ∀ᵐ z ∂law q, MapClusterPt (fun i => cross q (F i) h) atTop (vector F z) := by
  classical
  let _ := Fintype.ofFinite I
  filter_upwards [ae_all_iff.mpr fun k : ℕ =>
    visits hf hh hv (show 0 < (1:ℝ)/(k+1) by positivity)] with z hz
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, he, hu⟩ := Metric.mem_nhds_iff.mp hs
  have ht : Tendsto (fun k : ℕ => (1:ℝ)/(k+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const he).exists
  refine (hz k).mono fun n hn => hu ?_
  rw [Metric.mem_ball, dist_pi_lt_iff he]
  intro i
  rw [Real.dist_eq]
  exact (hn i).trans hk

end Rati.SLT.Phase.Stream.LIL
