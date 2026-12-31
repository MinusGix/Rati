/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Cooling
import RatiSLT.Analytic.PathSelection
import RatiSLT.Analytic.PosteriorMixture

/-!
# All weak phase limits under deterministic cooling

No power calendar, fixed prior weights, finite observation space
or integrable absolute reference logs are required. It suffices
that the reference log likelihood *ratios* to one anchor are in L².
Temperature tends to zero and n times temperature tends to infinity.

The random local Watanabe corrections then freeze at the intrinsic
amplitudes. A single Gaussian contrast vector governs every limit.
Keeping its exact coincidences is essential when two basins induce
the same log likelihood ratios up to constants on the true support.
-/

noncomputable section
namespace Rati.SLT.Phase.Cooling

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Basin Gibbs
open scoped ProbabilityTheory NNReal

variable {I X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X}
  (D : I → Basin q) (a : I)

/-- Labels have identical centered log likelihood ratios almost everywhere. -/
def twins : Setoid I where
  r i j := (D i).refScore (D a) =ᵐ[q] (D j).refScore (D a)
  iseqv := ⟨fun _ => EventuallyEq.rfl,fun h => h.symm,fun h k => h.trans k⟩

def scores (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :=
  Response.statistic q Xs ((D i).contrast (D a)) n ω

omit [MeasurableSpace Ω] in
theorem scores_eq (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :
    scores D a Xs n ω i = (√n)⁻¹ * ∑ k ∈ Finset.range n, (D i).refScore (D a) (Xs k ω) :=
  rfl

omit [IsProbabilityMeasure P] in
theorem respects [Finite I] (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, Respects (twins D a) (scores D a Xs n ω) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij => ?_
  change (D i).refScore (D a) =ᵐ[q] (D j).refScore (D a) at hij
  filter_upwards [ae_all_iff.mpr fun k =>
    (hiid.measurePreserving k).quasiMeasurePreserving.ae hij] with ω hw
  simp only [scores_eq,hw]

variable [IsProbabilityMeasure q]

section Gaussian
variable [Finite I] {Q : Measure (I → ℝ)} [IsProbabilityMeasure Q]

/-- One Gaussian experiment for *all* temperature and prior schedules. -/
structure Experiment (D : I → Basin q) (a : I) (Xs : ℕ → Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] (Q : Measure (I → ℝ)) [IsProbabilityMeasure Q] : Prop where
  gaussian : IsGaussian Q
  centered : ∀ i, ∫ z, z i ∂Q = 0
  covariance : ∀ i j, cov[fun z => z i, fun z => z j; Q] =
    cov[(D i).contrast (D a),(D j).contrast (D a);q]
  limit : TendstoInDistribution (scores D a Xs) atTop id (fun _ => P) Q

theorem experiment (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    ∃ (Q : Measure (I → ℝ)) (_ : IsProbabilityMeasure Q), Experiment D a Xs P Q := by
  obtain ⟨Q,hQ,hg,hc,hv,hl⟩ := Response.vector hiid
    (fun i => (D i).measurable_reference.sub (D a).measurable_reference) h₂
  exact ⟨Q,hQ,hg,hc,hv,hl⟩

namespace Experiment
variable {D a}

/-- Every difference is a centered Gaussian, degenerate exactly on twins. -/
theorem difference (H : Experiment D a Xs P Q) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (i j : I) :
    ∃ v : ℝ≥0, (v = 0 ↔ twins D a i j) ∧
      Q.map (fun z => z i - z j) = gaussianReal 0 v := by
  let f := (D i).refScore (D a) - (D j).refScore (D a)
  have hi := (D i).refScore_score (D a) (h₂ i)
  have hj := (D j).refScore_score (D a) (h₂ j)
  have hf : MemLp f 2 q := hi.second.sub hj.second
  have hz : ∫ x, f x ∂q = 0 := by
    rw [integral_sub' (hi.second.integrable (by norm_num))
      (hj.second.integrable (by norm_num)),hi.zero,hj.zero,sub_zero]
  refine ⟨Var[f;q].toNNReal,?_,?_⟩
  · rw [toNNReal_eq_zero,show Var[f;q] ≤ 0 ↔ Var[f;q] = 0 from
      ⟨fun h => le_antisymm h (variance_nonneg _ _),fun h => h.le⟩]
    constructor
    · intro hv
      have hh := ae_eq_integral_of_variance_eq_zero hf hv
      rw [hz] at hh
      exact hh.mono fun x hx => sub_eq_zero.mp hx
    intro h
    rw [variance_congr (show f =ᵐ[q] 0 from h.mono fun x hx => sub_eq_zero.mpr hx),variance_zero]
  have hd := H.limit.continuous_comp ((continuous_apply i).sub (continuous_apply j))
  have he (n : ℕ) (ω : Ω) :
      scores D a Xs n ω i - scores D a Xs n ω j =
        (√n)⁻¹ * (∑ k ∈ Finset.range n, f (Xs k ω) - n * ∫ x, f x ∂q) := by
    rw [hz]
    simp only [scores_eq, f, Pi.sub_apply, Finset.sum_sub_distrib, mul_zero, sub_zero, mul_sub]
  have hm := tendstoInDistribution_unique _ (hd.congr (fun n => ae_of_all _ (he n))
    EventuallyEq.rfl) (centered_clt (hi.measurable.sub hj.measurable) hf hiid)
  rw [Measure.map_id] at hm
  exact hm

/-- For each deterministic base distribution, all ties at positive
weights are coincidences of the underlying centered log likelihoods. -/
theorem regular (H : Experiment D a Xs P Q) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (p : I → ℝ) :
    ∀ᵐ z ∂Q, Regular (twins D a) p z := by
  have he (i j : I) (t : ℝ) : ∀ᵐ z ∂Q,
      (twins D a i j → z i = z j) ∧ (z i - z j = t → twins D a i j ∧ t = 0) := by
    obtain ⟨v,hv,hm⟩ := H.difference hiid h₂ i j
    have hmeas : Measurable (fun z : I → ℝ => z i - z j) := by fun_prop
    by_cases h : twins D a i j
    · have hr : ∀ᵐ z ∂Q, z i - z j = 0 := by
        rw [ae_iff]
        have he' := Measure.map_apply hmeas (measurableSet_singleton (0:ℝ)).compl (μ := Q)
        rw [hm,hv.mpr h,gaussianReal_zero_var] at he'
        simpa [preimage] using he'.symm
      filter_upwards [hr] with z hz
      exact ⟨fun _ => sub_eq_zero.mp hz,fun ht => ⟨h,ht.symm.trans hz⟩⟩
    have ht : gaussianReal 0 v {t} = 0 :=
      gaussianReal_absolutelyContinuous _ (mt hv.mp h) (measure_singleton _)
    rw [← hm,Measure.map_apply hmeas (measurableSet_singleton _)] at ht
    have hn : ∀ᵐ z ∂Q, z i - z j ≠ t := by rw [ae_iff]; simpa [preimage] using ht
    filter_upwards [hn] with z hz
    exact ⟨fun hr => (h hr).elim,fun hh => (hz hh).elim⟩
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    he i j (log (p j) - log (p i))] with z hz
  refine ⟨fun i j => (hz i j).1,fun i j hi hj hw => ?_⟩
  have ht := congrArg log hw
  simp only [weighted, log_mul hi.ne' (exp_pos _).ne',log_mul hj.ne' (exp_pos _).ne',
    log_exp] at ht
  obtain ⟨hr,heq⟩ := (hz i j).2 (by linarith)
  exact ⟨hr,log_injOn_pos hj hi (sub_eq_zero.mp heq)⟩

end Experiment
end Gaussian

/-! ## From analytic evidence to a finite comparison -/

variable {b : ℕ → ℝ}

/-- Effective sample size. -/
def time (b : ℕ → ℝ) (n : ℕ) : ℝ := n * b n

/-- Size of the empirical reference fluctuations. -/
def width (b : ℕ → ℝ) (n : ℕ) : ℝ := b n * √n

/-- The deterministic part of the log evidence, including log prior w.
For integrable reference logs it is
wᵢ + t(Lₐ − Lᵢ) − λᵢ log t + (mᵢ−1) log log t + log Aᵢ. -/
def drift (b : ℕ → ℝ) (w : ℕ → I → ℝ) (n : ℕ) (i : I) :=
  w n i - (D i).anchoredCost (D a) (time b n)

def error (b : ℕ → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :=
  -log (D i).amplitude - ((D i).energy (b n) Xs (n,ω) -
    (D i).approximation (b n) (time b n) Xs (n,ω))

omit [IsProbabilityMeasure P] in
theorem measurable_error [Countable I] (hiid : IsIIDSample q Xs P) (n : ℕ) :
    AEMeasurable (error D b Xs n) P := by
  refine aemeasurable_pi_iff.mpr fun i => ?_
  have hm : Measurable (fun ω => (D i).approximation (b n) (time b n) Xs (n,ω)) := by
    simp only [approximation]
    have hf := (D i).measurable_fit hiid n
    fun_prop
  exact aemeasurable_const.sub (((D i).measurable_energy hiid (b n) n).sub hm.aemeasurable)

theorem error_limit [Fintype I] (hiid : IsIIDSample q Xs P) (hb : Tendsto b atTop (𝓝 0))
    (ht : Tendsto (time b) atTop atTop) :
    TendstoInMeasure P (error D b Xs) atTop (fun _ => 0) := by
  refine (tendsto_inProbability_iff (P := P) (f := fun x : ℕ × Ω => error D b Xs x.1 x.2)).mp
    (tendsto_pi_nhds.mpr fun i => ?_)
  have h := ((D i).tempering hiid (b := b ∘ Prod.fst) (hb.comp horizon)
    (ht.comp horizon)).energy_limit
  simpa only [sub_self,Pi.zero_apply,comp_apply, time, error] using
    h.const_sub (-log (D i).amplitude)

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem score_scale (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :
    √n * scores D a Xs n ω i =
      n * (D a).fit Xs (n,ω) - n * (D i).fit Xs (n,ω) - n * (D i).meanContrast (D a) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [scores_eq, mul_inv_cancel_left₀ (by positivity : √(n:ℝ) ≠ 0)]
  exact (D i).refScore_sum (D a) Xs ω n

omit [MeasurableSpace Ω] in
theorem energy_identity (Xs : ℕ → Ω → X) (b : ℕ → ℝ) (w : ℕ → I → ℝ)
    (n : ℕ) (ω : Ω) (i : I) :
    w n i - (D i).energy (b n) Xs (n,ω) =
      drift D a b w n i + width b n * scores D a Xs n ω i + error D b Xs n ω i -
        b n * (n * (D a).fit Xs (n,ω)) := by
  simp only [drift,anchoredCost,time,width,error,approximation]
  linear_combination -(b n) * score_scale D a Xs n ω i

section Posterior

variable {Q : Measure (I → ℝ)} [IsProbabilityMeasure Q]
  [Fintype I] [Nonempty I] {w : ℕ → I → ℝ} {u : Pattern I} {φ : ℕ → ℕ}

/-- Actual posterior over basins with unnormalized log prior w. -/
def mass (b : ℕ → ℝ) (w : ℕ → I → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  (posterior (energies D (b n) Xs (n,ω) - w n)).prob

omit [MeasurableSpace Ω] in
theorem mass_eq (Xs : ℕ → Ω → X) (b : ℕ → ℝ) (w : ℕ → I → ℝ) (n : ℕ) (ω : Ω) :
    mass D b w Xs n ω = Gibbs.law univ
      (drift D a b w n + width b n • scores D a Xs n ω + error D b Xs n ω) := by
  rw [mass, Gibbs.posterior_eq, ← Pattern.law_shift _
    (drift D a b w n + width b n • scores D a Xs n ω + error D b Xs n ω)
    (-(b n * (n * (D a).fit Xs (n,ω))))]
  congr 1
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply, Pi.sub_apply,energies]
  linarith only [energy_identity D a Xs b w n ω i]

namespace Experiment
variable {D a}

/-- Selection along any diverging sequence of dates. The noise and
the selected posterior are on the very same probability space. -/
theorem select (H : Experiment D a Xs P Q) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop)
    (hφ : Tendsto φ atTop atTop)
    (ha : u.Approaches (twins D a) (width b ∘ φ) (drift D a b w ∘ φ)) :
    TendstoInDistribution (fun k ω =>
      (scores D a Xs (φ k) ω, mass D b w Xs (φ k) ω)) atTop
      (fun z => (z,u.resolve z)) (fun _ => P) Q := by
  have hs : ∀ᶠ n in atTop, 0 ≤ width b (φ n) := by
    filter_upwards [hφ.eventually (ht.eventually_gt_atTop 0)] with n hn
    exact mul_nonneg (pos_of_mul_pos_right hn (Nat.cast_nonneg _)).le (sqrt_nonneg _)
  have h := H.limit.prodMk_of_tendstoInMeasure_const _ _ _
    (error_limit D hiid hb ht) (measurable_error D hiid)
  have hk : TendstoInDistribution (fun k ω =>
      (scores D a Xs (φ k) ω, error D b Xs (φ k) ω)) atTop
      (fun z => (z,0)) (fun _ => P) Q :=
    ⟨fun k => h.forall_aemeasurable (φ k),h.aemeasurable_limit,h.tendsto.comp hφ⟩
  simp only [mass_eq D a]
  exact Pattern.selection (Pattern.valid ha hs) ha hk (fun n => respects D a hiid (φ n))
    (H.regular hiid h₂ _)

/-- All subsequences of one calendar are governed by the same
contrast vector. Apply `Describes.cluster_iff` or `Describes.limit_iff`
without any hypothesis that the deterministic data have limits. -/
theorem weights (H : Experiment D a Xs P Q) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop) (w : ℕ → I → ℝ) :
    Pattern.Describes (twins D a) (width b) (drift D a b w) (mass D b w Xs) P
      Pattern.resolve Q :=
  fun _ _ hφ ha => (H.select hiid h₂ hb ht hφ ha).continuous_comp continuous_snd

end Experiment
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_mass (hiid : IsIIDSample q Xs P)
    (b : ℕ → ℝ) (w : ℕ → I → ℝ) (n : ℕ) :
    AEMeasurable (mass D b w Xs n) P := by
  change AEMeasurable (fun ω => mass D b w Xs n ω) P
  simp only [mass,Gibbs.posterior_eq]
  refine (Gibbs.continuous univ_nonempty).measurable.comp_aemeasurable
    (f := fun ω => -(energies D (b n) Xs (n,ω) - w n)) ?_
  exact aemeasurable_pi_iff.mpr fun i =>
    (((D i).measurable_energy hiid _ _).sub aemeasurable_const).neg

theorem width_nonneg (ht : Tendsto (time b) atTop atTop) :
    ∀ᶠ n in atTop, 0 ≤ width b n := by
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  exact mul_nonneg (pos_of_mul_pos_right hn (Nat.cast_nonneg _)).le (sqrt_nonneg _)

theorem rates (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop) :
    Tendsto (fun n => width b n / time b n) atTop (𝓝 0) ∧
    Tendsto (fun n => width b n * width b n / time b n) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · refine hr.inv_tendsto_atTop.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0,eventually_gt_atTop 0] with n hn h
    have hp : 0 < b n := pos_of_mul_pos_right hn (Nat.cast_nonneg _)
    simp only [width,time,Pi.inv_apply]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  refine hb.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  rw [eq_div_iff hn.ne']
  simp only [width,time]
  rw [mul_mul_mul_comm, mul_self_sqrt (Nat.cast_nonneg _)]
  ring

/-- The score visible on the extensive scale. -/
def reward (r : I → ℝ) (i : I) := r i + (D i).meanContrast (D a)

omit [Fintype I] [Nonempty I] in
theorem drift_rate (ht : Tendsto (time b) atTop atTop) (w : ℕ → I → ℝ) (r : I → ℝ) :
    (∀ i, Tendsto (fun n => drift D a b w n i / time b n) atTop (𝓝 (reward D a r i))) ↔
    ∀ i, Tendsto (fun n => w n i / time b n) atTop (𝓝 (r i)) := by
  have hc (i) : Tendsto (fun n => (D i).anchoredCost (D a) (time b n) / time b n)
      atTop (𝓝 (-(D i).meanContrast (D a))) := by
    have he := ((Profile.realPenalty_div (D i).lam ((D i).m - (1:ℝ))).comp ht).sub
      ((tendsto_const_nhds (x := log (D i).amplitude)).div_atTop ht)
    have hh := he.const_add (-(D i).meanContrast (D a))
    simp only [sub_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 1] with n hn
    have hp := zero_lt_one.trans hn
    simp only [comp_apply,anchoredCost,laplaceScale,log_mul
      (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos hn) _).ne',log_rpow hp,
      log_rpow (log_pos hn)]
    field_simp
    ring
  simp only [reward,drift,sub_div]
  constructor
  · intro h i
    simpa only [sub_add_cancel, add_neg_cancel_right] using (h i).add (hc i)
  intro h i
  simpa only [sub_neg_eq_add] using (h i).sub (hc i)

section Design

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- A criterion usable for any statistic whose limit is determined
by the cooling pattern. The log prior at date n can be chosen freely
subject only to the prescribed extensive rate. -/
theorem design_law (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop)
    (Y : ℕ → (I → ℝ) → Ω → E) (hm : ∀ n c, AEMeasurable (Y n c) P)
    (F : Pattern I → (I → ℝ) → E) (h : ∀ w : ℕ → I → ℝ,
      Pattern.Describes (twins D a) (width b) (drift D a b w)
        (fun n => Y n (w n)) P F Q)
    (r : I → ℝ) (μ : Measure E) [IsProbabilityMeasure μ] :
    (∃ w : ℕ → I → ℝ, (∀ i, Tendsto (fun n => w n i / time b n) atTop (𝓝 (r i))) ∧
      TendstoInDistribution (fun n => Y n (w n)) atTop id (fun _ => P) μ) ↔
      ∀ c, Pattern.Visits (width b) c → ∃ u : Pattern I, u.regime = c ∧
        u.Valid (twins D a) ∧ {i | 0 < u.base i} ⊆ face univ (reward D a r) ∧
        Q.map (F u) = μ := by
  let := WeakLaws.weakMetric E
  let prior (n : ℕ) (v : I → ℝ) (i : I) := v i + (D i).anchoredCost (D a) (time b n)
  let law (n : ℕ) (v : I → ℝ) : ProbabilityMeasure E :=
    ⟨P.map (Y n (prior n v)),(Measure.isProbabilityMeasure_map_iff (hm _ _)).mpr inferInstance⟩
  let m : ProbabilityMeasure E := ⟨μ,inferInstance⟩
  have hd (v : ℕ → I → ℝ) : drift D a b (fun n => prior n (v n)) = v := by
    ext n i
    simp only [drift,prior,add_sub_cancel_right]
  have he (φ : ℕ → ℕ) (v : ℕ → I → ℝ) (u : Pattern I) (hφ : Tendsto φ atTop atTop)
      (ha : u.Approaches (twins D a) (width b ∘ φ) (v ∘ φ)) :
      Tendsto (fun k => law (φ k) (v (φ k))) atTop (𝓝 m) ↔ Q.map (F u) = μ := by
    have H := h (fun n => prior n (v n)) u φ hφ (by rw [hd]; exact ha)
    let ν : ProbabilityMeasure E := ⟨Q.map (F u),
      (Measure.isProbabilityMeasure_map_iff H.aemeasurable_limit).mpr inferInstance⟩
    have hn : Tendsto (fun k => law (φ k) (v (φ k))) atTop (𝓝 ν) := H.tendsto
    exact ⟨fun ht => congrArg (fun ρ : ProbabilityMeasure E => (ρ : Measure E))
        (tendsto_nhds_unique hn ht),
      fun hh => (show ν = m from Subtype.ext hh) ▸ hn⟩
  rw [← Pattern.design (twins D a) (reward D a r) (width_nonneg ht) ht
    (rates hb ht).1 (rates hb ht).2 law m (fun u => Q.map (F u) = μ) he]
  constructor
  · rintro ⟨w,hw,hY⟩
    refine ⟨drift D a b w,(drift_rate D a ht w r).mpr hw,?_⟩
    have he' (n) : prior n (drift D a b w n) = w n := by
      ext i
      simp only [prior,drift,sub_add_cancel]
    have hh : Tendsto (β := ProbabilityMeasure E) (fun n => (⟨P.map (Y n (w n)),
        (Measure.isProbabilityMeasure_map_iff (hm _ _)).mpr inferInstance⟩ : ProbabilityMeasure E))
        atTop (𝓝 m) := by simpa only [Measure.map_id,m] using hY.tendsto
    refine hh.congr ?_
    intro n
    exact Subtype.ext (congrArg (fun u => P.map (Y n u)) (he' n).symm)
  rintro ⟨v,hv,hY⟩
  refine ⟨fun n => prior n (v n),(drift_rate D a ht _ r).mp ?_,
    fun n => hm n _,aemeasurable_id,?_⟩
  · rw [hd]
    exact hv
  simpa only [Measure.map_id,m] using hY

/-- Complete inverse problem for temperatures with arbitrary
oscillations. In particular at rate r = 0 every pattern is attainable
on the loss-minimizing face. A law common to all cluster scales is
attained by a single deterministic sequence of priors. -/
theorem Experiment.design {D : I → Basin q} {a : I} (H : Experiment D a Xs P Q)
    (hiid : IsIIDSample q Xs P) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop)
    (r : I → ℝ) (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] :
    (∃ w : ℕ → I → ℝ, (∀ i, Tendsto (fun n => w n i / time b n) atTop (𝓝 (r i))) ∧
      TendstoInDistribution (mass D b w Xs) atTop id (fun _ => P) μ) ↔
      ∀ c, Pattern.Visits (width b) c → ∃ u : Pattern I, u.regime = c ∧
        u.Valid (twins D a) ∧ {i | 0 < u.base i} ⊆ face univ (reward D a r) ∧
        Q.map u.resolve = μ :=
  design_law D a hb ht (fun n c => mass D b (fun _ => c) Xs n)
    (fun n c => measurable_mass D hiid b (fun _ => c) n)
    Pattern.resolve (H.weights hiid h₂ hb ht) r μ

end Design

/-! ## The centered free energy and its law -/

/-- Residual at the best empirical Watanabe benchmark. The benchmark
retains the random reference fits, but none of the chart errors. -/
def centered (b : ℕ → ℝ) (w : ℕ → I → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  totalEnergy (energies D (b n) Xs (n,ω) - w n) - b n * (n * (D a).fit Xs (n,ω)) +
    Finset.univ.sup' Finset.univ_nonempty
      (drift D a b w n + width b n • scores D a Xs n ω)

def peak (p e : I → ℝ) := Finset.univ.sup' Finset.univ_nonempty
  (fun i => p i * exp (-e i))

theorem peak_continuous : Continuous (uncurry (peak (I := I))) := by
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
  exact ((continuous_apply i).comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd).neg.rexp

theorem peak_pos {p : I → ℝ} (hp : p ∈ simplex univ) (e : I → ℝ) : 0 < peak p e := by
  obtain ⟨i,hi⟩ := some_pos hp
  exact (mul_pos hi (exp_pos _)).trans_le
    (Finset.le_sup' (fun k => p k * exp (-e k)) (Finset.mem_univ i))

omit [MeasurableSpace Ω] in
theorem centered_eq (b : ℕ → ℝ) (w : ℕ → I → ℝ) (Xs : ℕ → Ω → X)
    (n : ℕ) (ω : Ω) :
    centered D a b w Xs n ω = log (peak (mass D b w Xs n ω) (error D b Xs n ω)) := by
  let v := drift D a b w n + width b n • scores D a Xs n ω
  let p := mass D b w Xs n ω
  let e := error D b Xs n ω
  let F := energies D (b n) Xs (n,ω) - w n
  let c := totalEnergy F - b n * (n * (D a).fit Xs (n,ω))
  have he (i : I) : p i * exp (-e i) = exp (c + v i) := by
    rw [← exp_log (show 0 < p i from posterior_pos F i), ← exp_add, exp_eq_exp]
    change log (posterior F i) + _ = _
    rw [log_posterior]
    simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,c,e,F,Pi.sub_apply,energies]
    linarith only [energy_identity D a Xs b w n ω i]
  obtain ⟨i,hi,hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have hh : peak p e = p i * exp (-e i) := by
    refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_)
      (Finset.le_sup' (fun k => p k * exp (-e k)) hi)
    rw [he,he,exp_le_exp, add_le_add_iff_left, ← hv]
    exact Finset.le_sup' _ hj
  change c + Finset.univ.sup' Finset.univ_nonempty v = log (peak p e)
  rw [hv,hh,he,log_exp]

private theorem log_peak_limit {Y : ℕ → Ω → (I → ℝ) × (I → ℝ)}
    {Z : (I → ℝ) → I → ℝ}
    (h : TendstoInDistribution Y atTop (fun z => (Z z, 0)) (fun _ => P) Q)
    (hp : ∀ᵐ z ∂Q, Z z ∈ simplex univ) :
    TendstoInDistribution (fun n ω => ((Y n ω).1, log (uncurry peak (Y n ω)))) atTop
      (fun z => (Z z,log (peak (Z z) 0))) (fun _ => P) Q := by
  let f (x : (I → ℝ) × (I → ℝ)) := (x.1,log (uncurry peak x))
  have hf : Measurable f :=
    measurable_fst.prodMk (peak_continuous.measurable.log)
  refine moving_map (C := univ) (g := fun _ => f) (G := f) h
    (fun _ => ae_of_all _ fun _ => mem_univ _) (fun _ => hf)
    (hf.comp_aemeasurable h.aemeasurable_limit) ?_
  filter_upwards [hp] with z hz
  have hc : ContinuousAt f (Z z, 0) :=
    continuousAt_fst.prodMk_nhds (peak_continuous.continuousAt.log (peak_pos hz _).ne')
  exact hc.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds)

/-- Joint posterior and free-energy classification. In particular
the order-one residual is zero on a pure winner and is exactly the
logarithm of the largest limiting share on every tied face. -/
theorem Experiment.free_energy {D : I → Basin q} {a : I} (H : Experiment D a Xs P Q)
    (hiid : IsIIDSample q Xs P) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop)
    (w : ℕ → I → ℝ) :
    Pattern.Describes (twins D a) (width b) (drift D a b w)
      (fun n ω => (mass D b w Xs n ω, Cooling.centered D a b w Xs n ω)) P
      (fun u z => (u.resolve z, log (Finset.univ.sup' Finset.univ_nonempty (u.resolve z)))) Q := by
  intro u φ hφ ha
  have hh := (H.weights hiid h₂ hb ht w u φ hφ ha).prodMk_of_tendstoInMeasure_const
    _ _ _ ((error_limit D hiid hb ht).comp hφ) (fun k => measurable_error D hiid (φ k))
  have hu := Pattern.valid ha (hφ.eventually (width_nonneg ht))
  have hc := log_peak_limit hh
    ((H.regular hiid h₂ _).mono fun _ => Pattern.resolve_mem hu)
  simpa only [comp_def,centered_eq,Function.uncurry,peak,Pi.zero_apply,neg_zero,exp_zero,mul_one]
    using hc

/-! ## Rigidity when the reference noise scale does not converge -/

variable {c : ℝ} {p : I → ℝ}

omit [Nonempty I] [IsProbabilityMeasure Q] in
theorem posterior_log_odds {i j : I} {v : ℝ≥0}
    (h : Q.map (fun z => z i - z j) = gaussianReal 0 v)
    (hp : p ∈ simplex univ) (hi : 0 < p i) (hj : 0 < p j) (c : ℝ) :
    (Q.map (Pattern.bounded c p).resolve).map (fun z => log (z i / z j)) =
      gaussianReal (log (p i / p j)) (.mk (c ^ 2) (sq_nonneg _) * v) := by
  have hd : HasLaw (fun z => z i - z j) (gaussianReal 0 v) Q := ⟨by fun_prop,h⟩
  have he := (gaussianReal_const_add (gaussianReal_const_mul hd c) (log (p i / p j))).map_eq
  rw [Measure.map_map (by fun_prop) (Pattern.measurable _)]
  simpa only [comp_def,Pattern.resolve,update_log_odds hp c _ hi hj,mul_zero,zero_add] using he

omit [Nonempty I] [IsProbabilityMeasure Q] in
theorem positive_law (hp : p ∈ simplex univ) (c : ℝ) {i : I} (hi : 0 < p i)
    {u : Pattern I} (h : Q.map (Pattern.bounded c p).resolve = Q.map u.resolve) :
    ∀ᵐ z ∂Q, 0 < u.resolve z i := by
  apply ae_of_ae_map (p := fun r => 0 < r i) u.measurable.aemeasurable
  rw [← h,ae_map_iff (Pattern.measurable _).aemeasurable
    (measurableSet_lt measurable_const (measurable_pi_apply i))]
  exact ae_of_all _ fun z => (update_pos_iff hp _ _).mpr hi

namespace Experiment
variable {D a}

/-- The full law identifies a finite scale as soon as the base
assigns positive weight to two distinct centered references. The
other pattern may even be at infinite scale. -/
theorem identify (H : Experiment D a Xs P Q) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : 0 ≤ c) (hp : p ∈ simplex univ) (hu : u.Valid (twins D a))
    (he : Q.map (Pattern.bounded c p).resolve = Q.map u.resolve)
    (hne : u.regime ≠ c) : OneClass (twins D a) p := by
  intro i j hi hj
  have hpos := (positive_law hp c hi he).and (positive_law hp c hj he)
  cases u with
  | diverging r t =>
    obtain ⟨z,hz,hi',hj'⟩ := ((H.regular hiid h₂ r).and hpos).exists
    exact hz.oneClass hu.1 t i j hi' hj'
  | bounded d r =>
    obtain ⟨z,hi',hj'⟩ := hpos.exists
    obtain ⟨v,hv,hm⟩ := H.difference hiid h₂ i j
    have hh := posterior_log_odds hm hp hi hj c
    rw [he,posterior_log_odds hm hu.2 ((update_pos_iff hu.2 (d • z) i).mp hi')
      ((update_pos_iff hu.2 (d • z) j).mp hj'),gaussianReal_ext_iff] at hh
    apply hv.mp
    by_contra hn
    have hd : d ^ 2 = c ^ 2 := congrArg NNReal.toReal (mul_right_cancel₀ hn hh.2)
    exact hne (congrArg (fun a : ℝ => (a : WithTop ℝ)) ((sq_eq_sq₀ hu.1 hc).mp hd))

omit [Nonempty I] in
theorem constant_law (H : Experiment D a Xs P Q) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (h : ∀ z, Regular (twins D a) u.base z → u.resolve z = p) :
    Q.map u.resolve = Measure.dirac p := by
  rw [Measure.map_congr (show u.resolve =ᵐ[Q] fun _ => p from
    (H.regular hiid h₂ _).mono h),Measure.map_const,measure_univ,one_smul]

/-- An oscillating width means at least two cluster values in the
extended half-line. At least one is finite. -/
def Oscillates (s : ℕ → ℝ) :=
  ∃ (c : ℝ) (d : WithTop ℝ), Pattern.Visits s c ∧ Pattern.Visits s d ∧ d ≠ c

theorem oscillates_iff {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 ≤ s n) :
    Oscillates s ↔ ¬ Tendsto s atTop atTop ∧ ¬ ∃ c, Tendsto s atTop (𝓝 c) := by
  constructor
  · rintro ⟨c,d,⟨φ,hφ,hc⟩,⟨ψ,hψ,hd⟩,hne⟩
    change Tendsto (s ∘ φ) atTop (𝓝 c) at hc
    refine ⟨fun ht => not_tendsto_atTop_of_tendsto_nhds hc (ht.comp hφ),?_⟩
    rintro ⟨r,hr⟩
    obtain rfl := tendsto_nhds_unique (hr.comp hφ) hc
    cases d using WithTop.recTopCoe with
    | top => exact not_tendsto_atTop_of_tendsto_nhds (hr.comp hψ) hd
    | coe u =>
      change Tendsto (s ∘ ψ) atTop (𝓝 u) at hd
      exact hne (congrArg (fun a : ℝ => (a : WithTop ℝ)) (tendsto_nhds_unique hd (hr.comp hψ)))
  have finite {y : ℕ → ℝ} (hy : ∀ᶠ n in atTop, 0 ≤ y n) (ht : ¬ Tendsto y atTop atTop) :
      ∃ (c : ℝ) (ψ : ℕ → ℕ), Tendsto ψ atTop atTop ∧ Tendsto (y ∘ ψ) atTop (𝓝 c) := by
    rw [tendsto_atTop, not_forall] at ht
    obtain ⟨b,hb⟩ := ht
    have hf : ∃ᶠ n in atTop, y n ∈ Icc 0 b :=
      ((not_eventually.mp hb).and_eventually hy).mono fun _ hn =>
        ⟨hn.2,(not_le.mp hn.1).le⟩
    obtain ⟨c,_,φ,hφ,hc⟩ := isCompact_Icc.tendsto_subseq' hf
    exact ⟨c,φ,hφ.tendsto_atTop,hc⟩
  rintro ⟨ht,hr⟩
  obtain ⟨c,φ,hφ,hc⟩ := finite hs ht
  by_contra hn
  refine hr ⟨c,tendsto_of_subseq_tendsto fun ψ hψ => ?_⟩
  by_cases htop : Tendsto (s ∘ ψ) atTop atTop
  · exact (hn ⟨c,⊤,⟨φ,hφ,hc⟩,⟨ψ,hψ,htop⟩,WithTop.top_ne_coe⟩).elim
  obtain ⟨d,ρ,hρ,hd⟩ := finite (hψ.eventually hs) htop
  have he : (d : WithTop ℝ) = c :=
    by_contra fun h => hn ⟨c,d,⟨φ,hφ,hc⟩,⟨ψ ∘ ρ,hψ.comp hρ,hd⟩,h⟩
  rw [WithTop.coe_eq_coe] at he
  exact ⟨ρ,he ▸ hd⟩

/-- Without restricting the prior at all, convergence under
oscillating width forces a deterministic law inside one class. -/
theorem rigidity (H : Experiment D a Xs P Q) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop)
    (ho : Oscillates (width b))
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    (hl : TendstoInDistribution (mass D b w Xs) atTop id (fun _ => P) μ) :
    ∃ p ∈ simplex univ, OneClass (twins D a) p ∧ μ = Measure.dirac p := by
  have hh := ((H.weights hiid h₂ hb ht w).limit_iff (width_nonneg ht)
    (measurable_mass D hiid b w) μ).mp hl
  have he (d) (hd : Pattern.Visits (width b) d) :
      ∃ u : Pattern I, u.regime = d ∧ u.Valid (twins D a) ∧ Q.map u.resolve = μ := by
    obtain ⟨u,hu,hr⟩ := hd.pattern (twins D a) (drift D a b w) (width_nonneg ht)
    obtain ⟨φ,hφ,ha⟩ := hr
    exact ⟨u,hu,Pattern.valid ha (hφ.eventually (width_nonneg ht)),hh _ ⟨φ,hφ,ha⟩⟩
  obtain ⟨c,d,hc,hd,hne⟩ := ho
  obtain ⟨u,hu,hv,hμ⟩ := he _ hc
  obtain ⟨w,hw,hwv,hμ'⟩ := he _ hd
  cases u with
  | diverging _ _ => exact (WithTop.top_ne_coe hu).elim
  | bounded k p =>
    have hclass := H.identify hiid h₂ hv.1 hv.2 hwv (hμ.trans hμ'.symm)
      (fun eq => hne (hw.symm.trans (eq.trans hu)))
    exact ⟨p,hv.2,hclass,hμ.symm.trans
      (H.constant_law hiid h₂ (fun _ hz => hclass.update_eq hv.2 hz.1 _))⟩

/-- At two or more recurring scales the inverse problem has a
simple closed answer. No nonlinear tuning of a deterministic prior
can produce a nonconstant weak limit of the weights. -/
theorem oscillating_iff (H : Experiment D a Xs P Q) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop)
    (ho : Oscillates (width b)) (r : I → ℝ) (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] :
    (∃ w : ℕ → I → ℝ, (∀ i, Tendsto (fun n => w n i / time b n) atTop (𝓝 (r i))) ∧
      TendstoInDistribution (mass D b w Xs) atTop id (fun _ => P) μ) ↔
      ∃ p ∈ simplex (face univ (reward D a r)), OneClass (twins D a) p ∧
        μ = Measure.dirac p := by
  have hd := H.design hiid h₂ hb ht r μ
  constructor
  · rintro ⟨w,hw,hl⟩
    obtain ⟨p,hp,hc,hμ⟩ := H.rigidity hiid h₂ hb ht ho hl
    obtain ⟨c,_,hv,-⟩ := ho
    obtain ⟨u,hu,hvalid,hs,he⟩ := hd.mp ⟨w,hw,hl⟩ c hv
    have ha : ∀ᵐ y ∂Q.map u.resolve, y = p := by rw [he,hμ]; simp
    obtain ⟨z,hz⟩ := (ae_of_ae_map u.measurable.aemeasurable ha).exists
    refine ⟨p,⟨hp.1,hp.2.1,?_⟩,hc,hμ⟩
    cases u with
    | diverging _ _ => exact (WithTop.top_ne_coe hu).elim
    | bounded k v =>
      intro i hi
      rw [← hz] at hi
      exact hs ((update_pos_iff hvalid.2 (k • z) i).mp hi)
  rintro ⟨p,hp,hc,hμ⟩
  apply hd.mpr
  intro c hv
  obtain ⟨u,he,hu,hs,h⟩ := hc.all_scales ⟨hp.1,hp.2.1,subset_univ _⟩ c
    (hv.nonneg (width_nonneg ht))
  exact ⟨u,he,hu,hs ▸ hp.2.2,(H.constant_law hiid h₂ h).trans hμ.symm⟩

end Experiment

section Observation

attribute [local instance] WeakLaws.weakMetric WeakLaws.secondCountable WeakLaws.borelSpace

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [SigmaCompactSpace Y]

/-- The same classification holds jointly with the random spatial
mixture, including when the deterministic calendar oscillates. -/
theorem Experiment.observed {D : I → Basin q} {a : I} (H : Experiment D a Xs P Q)
    (A : ∀ i, (D i).Atlas) (f : ∀ i, C((Fin (D i).d → ℝ), Y))
    (hiid : IsIIDSample q Xs P) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hb : Tendsto b atTop (𝓝 0)) (ht : Tendsto (time b) atTop atTop)
    (w : ℕ → I → ℝ) :
    Pattern.Describes (twins D a) (width b) (drift D a b w)
      (fun n ω => ((mass D b w Xs n ω, Cooling.centered D a b w Xs n ω),
        readMixture D f (mass D b w Xs n ω) (locations D (fun _ => b ∘ Prod.fst) Xs n ω))) P
      (fun u z => ((u.resolve z,log (Finset.univ.sup' Finset.univ_nonempty (u.resolve z))),
        readMixture D f (u.resolve z) (fun i => (A i).kernel 0))) Q := by
  intro u φ hφ ha
  let k : Locations D := fun i => (A i).kernel 0
  let c : I → ℕ × Ω → ℝ := fun _ => b ∘ Prod.fst
  have hk : Tendsto (fun x : ℕ × Ω => locations D c Xs x.1 x.2) (inProbability P) (𝓝 k) :=
    tendsto_pi_nhds.mpr fun i =>
      (A i).parameter_cooling hiid (hb.comp horizon) (ht.comp horizon)
  have hsub : Tendsto (fun x : ℕ × Ω => locations D c Xs (φ x.1) x.2)
      (inProbability P) (𝓝 k) :=
    tendsto_inProbability_iff.mpr ((tendsto_inProbability_iff.mp hk).comp hφ)
  let p n ω := (mass D b w Xs (φ n) ω, Cooling.centered D a b w Xs (φ n) ω)
  let l z := (u.resolve z,log (Finset.univ.sup' Finset.univ_nonempty (u.resolve z)))
  have hl : TendstoInDistribution p atTop l (fun _ => P) Q :=
    H.free_energy hiid h₂ hb ht w u φ hφ ha
  have hj : TendstoInDistribution (fun n ω => (p n ω,locations D c Xs (φ n) ω))
      atTop (fun z => (l z,k)) (fun _ => P) Q := by
    refine WeakLaws.close_law (hl.continuous_comp
      (continuous_id.prodMk (continuous_const (y := k)))) (fun n =>
        (hl.forall_aemeasurable n).prodMk (measurable_locations hiid (b := c)
          (fun _ n => by change AEMeasurable (fun _ : Ω => b n) P; exact aemeasurable_const) _)) ?_
    simpa only [comp_apply,id_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm k]
      using! (tendsto_iff_dist_tendsto_zero.mp hsub)
  have hc : Continuous (fun x : ((I → ℝ) × ℝ) × Locations D => (x.1.1,x.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  exact hj.continuous_comp (continuous_fst.prodMk ((observed_continuous D f).comp hc))

end Observation

end Posterior

end Rati.SLT.Phase.Cooling
