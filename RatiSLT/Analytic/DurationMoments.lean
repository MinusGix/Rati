/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.DurationTail

/-!
# Moments of limiting revision times

Every competing face with distinct optimal reference laws has a
positive, finite critical moment for its inverse-square passage
distribution. The lower bound of one half is sharp. On a line the
endpoint already diverges. In higher dimensions the upper bound
comes from repeating the positive-probability event that preserves a
strict leader while contracting normalized shortfall.

These statements concern moments of the limiting law. Convergence
of moments of sample passage times requires separate tail control.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Learning Grid

namespace Duration

variable {E : Type*} [MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {Y : E → ℝ} {p C : ℝ}

theorem fractional (hm : Measurable Y) (hn : ∀ z, 0 ≤ Y z)
    (hb : ∀ t, 0 < t → Q.real {z | t ≤ Y z} ≤ C / √t)
    (hp : 0 ≤ p) (hq : p < 1 / 2) : Integrable (fun z => Y z ^ p) Q := by
  let R := (4:ℝ)^p
  have hr : 0 < R := by unfold R; positivity
  have hR : R / 2 < 1 := by
    have h := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 4) hq
    rw [← sqrt_eq_rpow,show √(4:ℝ) = 2 by norm_num] at h
    exact (div_lt_one zero_lt_two).mpr h
  let f z := Y z ^ p
  let A n := {z | Y z ∈ Icc ((4:ℝ)^n) (4^(n+1))}
  have hf : Measurable f := hm.pow_const _
  have hA (n : ℕ) : MeasurableSet (A n) := hm measurableSet_Icc
  have he (n : ℕ) : ((4:ℝ)^n)^p = R^n := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4),mul_comm,rpow_mul_natCast (by norm_num)]
  have hu (n : ℕ) : ∀ᵐ z ∂Q.restrict (A n), ‖f z‖ ≤ R^(n+1) := by
    filter_upwards [ae_restrict_mem (hA n)] with z hz
    rw [Real.norm_of_nonneg (rpow_nonneg (hn z) p),← he]
    exact rpow_le_rpow (hn z) hz.2 hp
  have hi (n : ℕ) : IntegrableOn f (A n) Q :=
    IntegrableOn.of_bound (measure_lt_top Q _) hf.aestronglyMeasurable _ (hu n)
  have h (n : ℕ) : (∫ z in A n, ‖f z‖ ∂Q) ≤ C*R * (R/2)^n := by
    refine (integral_mono_ae (hi n).norm (integrable_const _) (hu n)).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    have hs : √((4:ℝ)^n) = 2^n := by
      rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm,sqrt_sq (by positivity)]
    have hx : Q.real (A n) ≤ C/2^n := by
      rw [← hs]
      exact (measureReal_mono (s₁ := A n) (s₂ := {z | (4:ℝ)^n ≤ Y z})
        (fun _ hz => hz.1)).trans (hb _ (by positivity))
    rw [div_pow,pow_succ]
    exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ R^n * R)).trans_eq (by ring)
  have hs := (summable_geometric_of_lt_one (by positivity) hR).mul_left (C*R)
  have hh := integrableOn_iUnion_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) h hs)
  have hl : IntegrableOn f {z | Y z ≤ 1} Q := by
    refine IntegrableOn.of_bound (measure_lt_top Q _) hf.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_le hm measurable_const)] with z hz
    rw [Real.norm_of_nonneg (rpow_nonneg (hn z) p)]
    exact rpow_le_one (hn z) hz hp
  refine integrableOn_univ.mp ((hl.union hh).mono_set ?_)
  intro z _
  rcases le_total (Y z) 1 with hz|hz
  · exact .inl hz
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hz (by norm_num : (1:ℝ) < 4)
  exact .inr (mem_iUnion.mpr ⟨n,h₁,h₂.le⟩)

/-- The Gaussian density is bounded below near zero. Inverse
square passage has no finite half moment or higher moment. -/
theorem gaussian {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (h : Integrable (fun x : ℝ => ((b / (s * |x|))^2)^p) (gaussianReal 0 1)) :
    p < 1/2 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => gaussianPDF_lt_top)] at h
  simp only [toReal_gaussianPDF,smul_eq_mul] at h
  let f := gaussianPDFReal 0 1
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  obtain ⟨z,hz,hf⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  have hp : 0 < f z := gaussianPDFReal_pos _ _ _ one_ne_zero
  let c := f z * ((b/s)^2)^p
  have h' : IntegrableOn (fun x : ℝ => x ^ (-(2*p))) (Ioo 0 1) := by
    refine ((h.div_const c).restrict).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have ht : 0 < x := hx.1
    rw [Real.norm_of_nonneg (rpow_nonneg ht.le _),abs_of_pos ht]
    rw [le_div_iff₀ (show 0 < c by unfold c; positivity)]
    have he : ((b / (s*x))^2)^p = ((b/s)^2)^p * x^(-(2*p)) := by
      rw [← div_div,div_pow,div_rpow (sq_nonneg _) (sq_nonneg _),
        ← rpow_natCast_mul ht.le,Nat.cast_ofNat,rpow_neg ht.le,div_eq_mul_inv]
    rw [he,mul_comm _ c,mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hf (show x ∈ Icc (0:ℝ) 1 from ⟨ht.le,hx.2.le⟩)) (by positivity)
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h']

/-- Passage times are nonnegative. If the limit has infinite p-th
moment, the actual rescaled p-th moments tend to infinity in the
extended reals, even when some finite budgets have infinite means. -/
theorem divergent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (h : TendstoInDistribution X atTop Y (fun _ => P) Q)
    (hn : ∀ n ω, 0 ≤ X n ω) (hy : ∀ z, 0 ≤ Y z)
    (hp : 0 < p) (hi : ¬ Integrable (fun z => Y z ^ p) Q) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂P) atTop (𝓝 ⊤) := by
  let f (x : ℝ) := |x| ^ p
  have hc : Continuous f := continuous_id.abs.rpow_const (fun _ => .inr hp.le)
  have hz : 0 ≤ f := fun _ => rpow_nonneg (abs_nonneg _) _
  have ht := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := Q.map Y) (μs := fun n => P.map (X n)) hc hz
    (fun _ hg => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hg)
  have hm := hc.measurable.ennreal_ofReal
  rw [lintegral_map' hm.aemeasurable h.aemeasurable_limit] at ht
  have he (n : ℕ) : ∫⁻ x, ENNReal.ofReal (f x) ∂P.map (X n) =
      ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂P := by
    rw [lintegral_map' hm.aemeasurable (h.forall_aemeasurable n)]
    simp only [f,abs_of_nonneg (hn n _)]
  simp only [he,f,abs_of_nonneg (hy _)] at ht
  have htop : (∫⁻ z, ENNReal.ofReal (Y z ^ p) ∂Q) = ⊤ := by
    by_contra h₀
    refine hi ⟨(h.aemeasurable_limit.pow_const p).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun z => rpow_nonneg (hy z) p)).mpr
      (lt_top_iff_ne_top.mpr h₀)
  rw [htop] at ht
  exact tendsto_order.2 ⟨fun _ hx => eventually_lt_of_lt_liminf (hx.trans_le ht),
    fun _ hx => (not_top_lt hx).elim⟩

section Contraction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace E] [BorelSpace E] {Z : ℕ → Ω → E} {U : Set E}

/-- Repeat one strict-lead contraction. The smaller closed set
in the transfer hypothesis keeps the new mass inside the original
open region so that the estimate can be iterated. -/
theorem lower (ht : TendstoInDistribution Z atTop id (fun _ => P) Q)
    (hu : IsOpen U) (hy : Continuous Y) (hp : 0 < Q ({z | Y z < 1} ∩ U))
    (hs : ∀ᶠ t in 𝓝[<] (1 : ℝ), Dilation.Transfer P Z Y U t) :
    ∃ e c A : ℝ, 0 < e ∧ e < 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ k : ℕ, A*c^k ≤ Q.real {z | Y z < e^k} := by
  obtain ⟨d,hd,hd',hd''⟩ := (hs.and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
      (show ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 from self_mem_nhdsWithin))).exists
  obtain ⟨r,t,s,c,F,hr,ht',hsc,hc,hF,hFU,h⟩ := hd
  obtain ⟨a,ha,ha'⟩ := exists_between hd''
  obtain ⟨e,he,he'⟩ := exists_between ha'
  have he₀ := (hd'.trans ha).trans he
  let V (x : ℝ) := {z | Y z < x} ∩ U
  have hV (x) : IsOpen (V x) := (isOpen_lt hy continuous_const).inter hu
  have hl (x : ℝ) (hx : 0 < x) : c/2 * Q.real (V x) ≤ Q.real (V (e*x)) := by
    rcases (show 0 ≤ Q.real (V x) from measureReal_nonneg).eq_or_lt with hz|hz
    · rw [← hz,mul_zero]
      exact measureReal_nonneg
    let B := Iic (a*x)
    have hB : IsClosed B := isClosed_Iic
    have hh : Y ⁻¹' B ∩ F ⊆ V (e*x) := fun z h₀ =>
      ⟨lt_of_le_of_lt h₀.1 (mul_lt_mul_of_pos_right he hx),hFU h₀.2⟩
    by_contra! hn
    have h₁ := hr.eventually (Dilation.open_lower ht (hV x) (half_pos hz).le
      (half_lt_self hz))
    have h₂ := ht'.eventually (Dilation.closed_upper ht
      ((hB.preimage hy).inter hF) ((measureReal_mono hh).trans_lt hn))
    obtain ⟨n,hw,hv,hk,h₃,h₄⟩ := (h.and (h₁.and (h₂.and
      ((hsc.eventually_const_lt hd').and (hsc.eventually_lt_const ha))))).exists
    have hg := hw (V x) inter_subset_right (hV x) B hB fun z hm => by
      exact (mul_le_mul_of_nonneg_left (show Y z ≤ x from le_of_lt hm.1) h₃.le).trans
        (mul_le_mul_of_nonneg_right h₄.le hx.le)
    linarith only [hg,hk,mul_lt_mul_of_pos_left hv hc]
  refine ⟨e,c/2,Q.real (V 1),he₀,he',half_pos hc,
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _),fun k => ?_⟩
  refine le_trans (b := Q.real (V (e^k))) ?_ (measureReal_mono inter_subset_left)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ',← mul_assoc,mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (half_pos hc).le).trans (hl _ (by positivity))

end Contraction

/-- A geometric lower bound at a geometric sequence of thresholds
rules out every sufficiently high moment, uniformly in the budget. -/
theorem high (hp : ∀ᵐ z ∂Q, 0 < Y z)
    (hl : ∃ e c A : ℝ, 0 < e ∧ e < 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ k : ℕ, A*c^k ≤ Q.real {z | Y z < e^k}) :
    ∀ᶠ p : ℝ in atTop, ∀ d : ℝ, 0 < d →
      ¬ Integrable (fun z => ((d / Y z)^2)^p) Q := by
  obtain ⟨e,c,A,he,he',hc,hA,h⟩ := hl
  have ht := tendsto_rpow_atTop_of_base_lt_one (e^2)
    (by linarith [sq_nonneg e]) (pow_lt_one₀ he.le he' (by decide : 2 ≠ 0))
  filter_upwards [ht.eventually_lt_const hc,eventually_gt_atTop 0] with p hh hq d hd hi
  let f z := ((d/Y z)^2)^p
  let B := (e^2)^p
  have hB : 0 < B := by unfold B; positivity
  have hu := (tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hB).mpr hh)).const_mul_atTop
    (by positivity : 0 < A*(d^2)^p)
  obtain ⟨k,hk⟩ := (hu.eventually_gt_atTop (∫ z, f z ∂Q)).exists
  let u := (d^2)^p / B^k
  have heq : u = ((d / e^k)^2)^p := by
    rw [div_pow,div_rpow (sq_nonneg _) (sq_nonneg _),pow_right_comm e k 2,
      ← rpow_natCast_mul (sq_nonneg _),mul_comm (k:ℝ),rpow_mul_natCast (sq_nonneg _)]
  have hsub : {z | Y z < e^k} ≤ᵐ[Q] {z | u ≤ f z} := by
    filter_upwards [hp] with z hz hz'
    rw [heq]
    exact rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hd.le hz hz'.le) _) hq.le
  have hw := (h k).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))
  have hf := mul_meas_ge_le_integral_of_nonneg
    (f := f) (.of_forall fun _ => rpow_nonneg (sq_nonneg _) _) hi u
  refine hk.not_ge (le_trans ?_ hf)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (show 0 ≤ u by unfold u; positivity))
  unfold u
  rw [div_pow]
  exact le_of_eq (by ring)

end Duration

variable {I X : Type*} [Fintype I] [Nonempty I] [MeasurableSpace X] {q : Measure X}
  [IsProbabilityMeasure q] {D : I → Basin q} {a j : I}
  {ν : ProbabilityMeasure (State I)} {p d : ℝ}

theorem duration_fractional (hν : Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < 1 / 2) :
    Integrable (fun z => ((d / shortfall z)^2)^p) (ν : Measure (State I)) := by
  obtain ⟨K,_,hk⟩ := duration_tail hν hi h₂ hc
  exact Duration.fractional (Y := fun z => (d / shortfall z)^2)
    ((measurable_const.div continuous_shortfall.measurable).pow_const 2)
    (fun _ => sq_nonneg _) (hk d · hd) hp hp'

/-- The universal fractional moment guarantee is sharp for every
nontrivial segment of optimal scores, including intermediate and
duplicate basins. -/
theorem Segment.duration_iff (h : Segment D a j) (hν : Limit q (optimalScores D a) ν)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hd : 0 < d) (hp : 0 ≤ p) :
    Integrable (fun z => ((d / shortfall z)^2)^p) (ν : Measure (State I)) ↔ p < 1 / 2 := by
  have hc := (mem_tied D a j).mp h.right
  refine ⟨fun hu => ?_,duration_fractional hν hi h₂ ⟨j,hc,h.distinct⟩ hd hp⟩
  have hiid := Stream.iid q
  have he := tendstoInDistribution_unique _ (turnover_of_limit hν hiid ha hi h₂ zero_lt_one)
    (h.half_normal hiid hi ha h₂ zero_lt_one)
  let f (x : ℝ) := ((d / x)^2)^p
  have hm : Measurable f := by unfold f; fun_prop
  have hf : Integrable f ((ν : Measure (State I)).map shortfall) :=
    (integrable_map_measure hm.aestronglyMeasurable
      continuous_shortfall.measurable.aemeasurable).mpr hu
  rw [he] at hf
  exact Duration.gaussian (half_pos (h.positive hi h₂)) hd
    ((integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).mp hf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xs : ℕ → Ω → X} {β : ℝ} {B : ℕ → Ω → ℝ} {s : ℕ → ℝ}

theorem Segment.duration_diverges (h : Segment D a j)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hb : Budget.Target P B β s d) (C : Passage.Choice 0) (hp : 1 / 2 ≤ p) :
    Tendsto (fun n => ∫⁻ ω,
      ENNReal.ofReal ((Budget.duration C (movement D β Xs) B s n ω)^p) ∂P)
      atTop (𝓝 ⊤) := by
  obtain ⟨ν,hν,_⟩ := revision_limit D a hiid ha hi h₂ hβ
  have ht := budget_limit hν hiid ha hi h₂ hβ
    ⟨j,(mem_tied D a j).mp h.right,h.distinct⟩ hb C
  exact Duration.divergent ht (fun _ _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun _ => sq_nonneg _) (by linarith)
    (fun hu => hp.not_gt ((h.duration_iff hν ha hi h₂ hb.pos (by linarith)).mp hu))

/-- For *every* nontrivial competitive face the duration law is
heavy-tailed. Strict-lead persistence rules out all sufficiently
high moments, regardless of the positive budget multiple. -/
theorem duration_heavy (hν : Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᶠ p : ℝ in atTop, ∀ d : ℝ, 0 < d →
      ¬ Integrable (fun z => ((d / shortfall z)^2)^p) (ν : Measure (State I)) := by
  classical
  apply Duration.high (shortfall_positive hν (Stream.iid q) hi h₂ hc)
  let G := optimalScores D a
  let Q := (ν : Measure (State I))
  let U (i : I) (n : ℕ) := ahead q G i (1/(n+1))
  have hf := fair_optimal _ _ hi h₂
  have hp := (turnover_positive_density hν hi h₂ hc).pos (le_refl 0) zero_lt_one
  rw [Measure.map_apply continuous_shortfall.measurable measurableSet_Ioo] at hp
  have hu : ∃ i n, 0 < Q ({z | shortfall z < 1} ∩ U i n) := by
    by_contra! hn
    have hz : ∀ᵐ z ∂Q, ∀ i n, z ∉ {z | shortfall z < 1} ∩ U i n :=
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun n =>
        measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (hn i n))))
    apply hp.ne'
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hz,hν.cover hf (Stream.iid q)] with z hw he hz'
    obtain ⟨i,n,h⟩ := he
    exact hw i n ⟨hz'.2,h⟩
  obtain ⟨i,n,hp'⟩ := hu
  obtain ⟨_,he,hb⟩ := pure_leader (Stream.iid q) hf.meas
  have h := hp'.trans_le (measure_mono inter_subset_right)
  exact Duration.lower (hb.of_limit hf hν) (open_ahead ..) continuous_shortfall hp'
    (hν.transfer hf hb (pure_state_past he hf.meas) (by positivity) h)

/-- Critical positive moment, common to all positive budget levels.
The endpoint is left open in general. On a segment it is excluded
by the exact Gaussian calculation. -/
theorem duration_threshold (hν : Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∃ θ : ℝ, 1 / 2 ≤ θ ∧ ∀ p d : ℝ, 0 ≤ p → 0 < d →
      (p < θ → Integrable (fun z => ((d / shortfall z)^2)^p) (ν : Measure (State I))) ∧
      (θ < p → ¬ Integrable (fun z => ((d / shortfall z)^2)^p) (ν : Measure (State I))) := by
  let Q := (ν : Measure (State I))
  let f (d p : ℝ) (z : State I) := ((d / shortfall z)^2)^p
  let S := {p : ℝ | 0 ≤ p ∧ ∃ d, 0 < d ∧ Integrable (f d p) Q}
  have hs {p : ℝ} (hp : 0 ≤ p) (hy : p < 1/2) : p ∈ S :=
    ⟨hp,1,zero_lt_one,duration_fractional hν hi h₂ hc zero_lt_one hp hy⟩
  have hS : S.Nonempty := ⟨0,hs le_rfl (by norm_num)⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (duration_heavy hν hi h₂ hc)
  have hB : BddAbove S := by
    refine ⟨M,?_⟩
    rintro y ⟨_,t,ht,h⟩
    exact le_of_not_gt fun h' => hM y h'.le t ht h
  refine ⟨sSup S,?_,fun p d hp hd => ⟨fun ht => ?_,fun ht hf =>
    ht.not_ge (le_csSup hB (show p ∈ S from ⟨hp,d,hd,hf⟩))⟩⟩
  · by_contra! h
    obtain ⟨p,hp,hp'⟩ := exists_between h
    have hz : 0 ≤ sSup S := Real.sSup_nonneg fun _ hy => hy.1
    exact hp.not_ge (le_csSup hB (hs (hz.trans hp.le) hp'))
  obtain ⟨u,⟨_,c,hc',hu⟩,hpu⟩ := exists_lt_of_lt_csSup hS ht
  have hm : Measurable (f c p) :=
    (((measurable_const.div continuous_shortfall.measurable).pow_const 2).pow_const _)
  have hi' : Integrable (f c p) Q := by
    refine ((integrable_const (1:ℝ)).fun_add hu).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    unfold f
    rw [Real.norm_of_nonneg (rpow_nonneg (sq_nonneg _) _)]
    rcases le_total ((c / shortfall z)^2) 1 with hl|hl
    · exact (rpow_le_one (sq_nonneg _) hl hp).trans (le_add_of_nonneg_right
        (rpow_nonneg (sq_nonneg _) _))
    exact (rpow_le_rpow_of_exponent_le hl hpu.le).trans (le_add_of_nonneg_left zero_le_one)
  refine (hi'.const_mul (((d/c)^2)^p)).congr (.of_forall fun z => ?_)
  dsimp only [f]
  rw [← mul_rpow (sq_nonneg _) (sq_nonneg _),← mul_pow,div_mul_div_cancel₀ hc'.ne']

/-- Even without a segment, sufficiently high moments of the actual
normalized passage dates diverge for every admissible target. -/
theorem duration_diverges (D : I → Basin q) (a : I)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᶠ p : ℝ in atTop, ∀ {B : ℕ → Ω → ℝ} {s : ℕ → ℝ} {d : ℝ},
      Budget.Target P B β s d → ∀ C : Passage.Choice 0,
      Tendsto (fun n => ∫⁻ ω,
        ENNReal.ofReal ((Budget.duration C (movement D β Xs) B s n ω)^p) ∂P)
        atTop (𝓝 ⊤) := by
  obtain ⟨ν,hν,_⟩ := revision_limit D a hiid ha hi h₂ hβ
  filter_upwards [duration_heavy hν hi h₂ hc,eventually_gt_atTop 0] with p hh hp B s d hb C
  exact Duration.divergent (budget_limit hν hiid ha hi h₂ hβ hc hb C)
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun _ => sq_nonneg _) hp (hh d hb.pos)

end Rati.SLT.Phase.Basin.Ensemble
