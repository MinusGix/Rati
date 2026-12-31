/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LeaderLag
import RatiSLT.Analytic.RevisionLaw

/-!
# Joint law of posterior turnover and terminal odds in any dimension

All loss minimizers contribute their centered log scores relative
to an anchor. Inferior references are replaced by the anchor in the
limit construction only. The observed weights are still computed
from the full posterior.

In the independent Gaussian recursion of BlockLaw, the state consists
of the score vector and an account. Send the account to its shortfall
from the largest score. The resulting limiting law governs simultaneous
posterior log odds and cumulative KL, with no covariance rank condition.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Learning

variable {I X Ω : Type*} [Fintype I] [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {hiid : IsIIDSample q Xs P} {β : ℝ}
  {D : I → Basin q} {a : I} {b : ℕ → Ω → ProbDist I ℝ}

/-- A contrast vector padded with zeros outside the optimal set.
Padding adds only duplicate copies of the anchor. -/
def optimalScores (D : I → Basin q) (a : I) (x : X) (i : I) := payoff D a i x

theorem fair_optimal (D : I → Basin q) (a : I) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    Grid.FairScores q (optimalScores D a) := by
  have h := payoff_fair D a hi h₂
  exact ⟨Measurable.of_eval fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩

section Path
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P]

open scoped Classical in
omit m in
theorem optimal_sum (D : I → Basin q) (a : I) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :
    Grid.scores (optimalScores D a) Xs n ω i =
      if i ∈ tied D a then fitLog D Xs n ω i - fitLog D Xs n ω a else 0 := by
  by_cases ht : i ∈ tied D a <;> simp [Grid.scores,Finset.sum_apply,
    optimalScores,payoff,ht,contrast_fitLog]

omit m in
theorem optimal_le (D : I → Basin q) (a : I) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :
    Grid.scores (optimalScores D a) Xs n ω i ≤ bestLog D a Xs n ω - fitLog D Xs n ω a := by
  rw [optimal_sum]
  split
  next hi => exact sub_le_sub (Finset.le_sup' _ hi) le_rfl
  next => exact sub_nonneg.mpr (Finset.le_sup' _ (tied_self D a))

theorem Follows.leader (h : Follows D a hiid b) : Grid.Leader hiid (optimalScores D a) b := by
  refine ⟨h.past,?_⟩
  filter_upwards [h.support] with ω hw n i hi j
  obtain ⟨ht,he⟩ := hw n i hi
  exact (optimal_le D a Xs n ω j).trans_eq (by rw [optimal_sum]; simp [ht,he])

variable [Nonempty I]

/-- Hindsight regret as a function of the terminal score and account. -/
def shortfall (z : Grid.State I) :=
  Finset.univ.sup' Finset.univ_nonempty z.1 - z.2

def read (z : Grid.State I) : Grid.State I := (z.1, shortfall z)

theorem continuous_shortfall : Continuous (shortfall (I := I)) :=
  (Continuous.finset_sup'_apply _ fun i _ => (continuous_apply i).comp continuous_fst).sub
    continuous_snd

theorem continuous_read : Continuous (read (I := I)) :=
  continuous_fst.prodMk continuous_shortfall

omit m in
theorem highest (D : I → Basin q) (a : I) (Xs : ℕ → Ω → X)
    (b : ℕ → Ω → ProbDist I ℝ) (n : ℕ) (ω : Ω) :
    Finset.univ.sup' Finset.univ_nonempty (Grid.state (optimalScores D a) Xs b n ω).1 =
      bestGain D a Xs n ω := by
  have he (i) : (Grid.state (optimalScores D a) Xs b n ω).1 i =
      Grid.scores (optimalScores D a) Xs n ω i / √n := (div_eq_inv_mul ..).symm
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    rw [he]
    exact div_le_div_of_nonneg_right (optimal_le ..) (sqrt_nonneg _)
  · obtain ⟨i,ht,hg⟩ := bestLog_attained D a Xs n ω
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
    rw [he,optimal_sum]
    simp [ht,hg,bestGain]

theorem Follows.shortfall (h : Follows D a hiid b) (n : ℕ) :
    regretScale D a Xs b n =ᵐ[P] fun ω =>
      Ensemble.shortfall (Grid.state (optimalScores D a) Xs b n ω) := by
  refine (h.hindsight n).trans (.of_forall fun ω => ?_)
  simp only [Ensemble.shortfall,highest]
  simp only [Grid.state, Grid.earned, Prod.smul_snd, smul_eq_mul, optimalScores,
    earnings,div_eq_inv_mul]
  rw [Finset.sum_comm (s := Finset.range n),Finset.mul_sum]

end Path

variable [Nonempty I]

open scoped Classical in
/-- Terminal log odds against a, scaled by β√n. The coordinates
outside the optimum are set to zero, since those have linear drift. -/
def terminal (D : I → Basin q) (a : I) (β : ℝ) (Xs : ℕ → Ω → X)
    (n : ℕ) (ω : Ω) (i : I) :=
  if i ∈ tied D a then surprise D a β Xs n ω - surprise D i β Xs n ω else 0

def revision (D : I → Basin q) (a : I) (β : ℝ) (Xs : ℕ → Ω → X)
    (n : ℕ) (ω : Ω) : Grid.State I :=
  (terminal D a β Xs n ω, turnover D β Xs n ω)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] m in
theorem terminal_eq (D : I → Basin q) (a i : I) (ht : i ∈ tied D a)
    (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    terminal D a β Xs n ω i =
      log (law D β Xs n ω i / law D β Xs n ω a) / (β * √n) := by
  simp only [terminal,ht,↓reduceIte,surprise,law,Real.log_div
    (posterior_pos _ _).ne' (posterior_pos _ _).ne']
  ring

theorem revision_meas (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (β : ℝ) (n : ℕ) :
    AEMeasurable (revision D a β Xs n) P := by
  have hm : AEMeasurable (terminal D a β Xs n) P := by
    refine AEMeasurable.of_eval fun i => ?_
    by_cases ht : i ∈ tied D a
    · simp only [terminal,ht,↓reduceIte]
      exact (surprise_meas D a hiid β n).sub (surprise_meas D i hiid β n)
    simp only [terminal,ht,↓reduceIte]
    exact aemeasurable_const
  exact hm.prodMk (turnover_integrable D hiid hi β n).aemeasurable

omit [IsProbabilityMeasure P] in
/-- Terminal optimal log odds have a pathwise score approximation. -/
theorem terminal_path (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => terminal D a β Xs n ω -
      (√n)⁻¹ • Grid.scores (optimalScores D a) Xs n ω) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun i => surprise_gap D a i hiid hi ha hβ] with ω hh
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases ht : i ∈ tied D a
  · have hu := (hh a).sub (hh i)
    rw [sub_zero] at hu
    refine hu.congr fun n => ?_
    simp only [Pi.sub_apply,terminal,ht,↓reduceIte,Pi.smul_apply,smul_eq_mul,optimal_sum]
    ring
  · simp only [Pi.sub_apply,terminal,ht,↓reduceIte,Pi.smul_apply,smul_eq_mul,
      optimal_sum,mul_zero,sub_zero,Pi.zero_apply]
    exact tendsto_const_nhds

/-- Joint comparison on the original stream. -/
theorem Follows.revision_gap (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    TendstoInMeasure P (fun n ω => revision D a β Xs n ω -
      read (Grid.state (optimalScores D a) Xs b n ω)) atTop 0 := by
  let S := Grid.state (optimalScores D a) Xs b
  have hs (n) : AEMeasurable (S n) P := (h.leader.second (fair_optimal D a hi h₂)).1 n
  have ht : Tendsto (fun x => terminal D a β Xs x.1 x.2 - (S x.1 x.2).1)
      (inProbability P) (𝓝 0) := by
    refine tendsto_inProbability_iff.mpr
      (tendstoInMeasure_of_tendsto_ae (fun n => ?_) (terminal_path D a hiid hi ha hβ))
    exact ((revision_meas D a hiid hi β n).fst.sub (hs n).fst).aestronglyMeasurable
  have hu : Tendsto (fun x => turnover D β Xs x.1 x.2 - Ensemble.shortfall (S x.1 x.2))
      (inProbability P) (𝓝 0) := by
    have h₀ : Tendsto (fun x => turnover D β Xs x.1 x.2 - regretScale D a Xs b x.1 x.2)
        (inProbability P) (𝓝 0) := tendsto_inProbability_iff.mpr (h.approximation ha hi h₂ hβ)
    refine h₀.congr' (eventually_of_ae (.of_forall fun n => ?_))
    filter_upwards [h.shortfall n] with ω he
    exact congrArg (_ - ·) he
  exact (tendsto_inProbability_iff.mp (ht.prodMk_nhds hu))

section Law

variable {ν : ProbabilityMeasure (Grid.State I)}

/-- **Arbitrary finite competition.** The entire joint law of
normalized optimal log odds and cumulative KL has a weak limit
determined by reference covariance. The Gaussian recursion places no
restriction on dimension, repeated references or degeneracy. -/
theorem revision_limit (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    ∃ ν : ProbabilityMeasure (Grid.State I), Grid.Limit q (optimalScores D a) ν ∧
      TendstoInDistribution (revision D a β Xs) atTop read
        (fun _ => P) (ν : Measure (Grid.State I)) := by
  have h := follows_leaders D a hiid
  obtain ⟨ν,hν,ht⟩ := h.leader.universal (fair_optimal D a hi h₂)
  exact ⟨ν,hν,tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (ht.continuous_comp continuous_read) (h.revision_gap ha hi h₂ hβ)
    (revision_meas D a hiid hi β)⟩

theorem revision_of_limit (h : Grid.Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    TendstoInDistribution (revision D a β Xs) atTop read
      (fun _ => P) (ν : Measure (Grid.State I)) := by
  obtain ⟨ρ,hr,ht⟩ := revision_limit D a hiid ha hi h₂ hβ
  exact (hr.congr h (fun _ => rfl)) ▸ ht

theorem turnover_of_limit (h : Grid.Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    TendstoInDistribution (turnover D β Xs) atTop shortfall
      (fun _ => P) (ν : Measure (Grid.State I)) :=
  (revision_of_limit h hiid ha hi h₂ hβ).continuous_comp (g := Prod.snd) continuous_snd

/-- The auxiliary limit also describes the shortfall of any
predictable selection of empirical leaders. -/
theorem Follows.regret_limit (h : Follows D a hiid b)
    (hν : Grid.Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    TendstoInDistribution (regretScale D a Xs b) atTop Ensemble.shortfall
      (fun _ => P) (ν : Measure (Grid.State I)) := by
  obtain ⟨ρ,hr,ht⟩ := h.leader.universal (fair_optimal D a hi h₂)
  have he := hr.congr hν (fun _ => rfl)
  subst ρ
  exact (ht.continuous_comp continuous_shortfall).congr
    (fun n => (h.shortfall n).symm) EventuallyEq.rfl

theorem shortfall_nonneg (hν : Grid.Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    0 ≤ᵐ[(ν : Measure (Grid.State I))] shortfall := by
  have h := follows_leaders D a hiid
  let f (y : ℝ) := max (-y) 0
  have hm : Continuous f := continuous_id.neg.max continuous_const
  have ht := (h.regret_limit hν hi h₂).continuous_comp hm
  have hu := (h.budget hi h₂).1.abs.tails.of_abs_le
    (X := fun n ω => f (regretScale D a Xs (leaders D a Xs) n ω))
    (.of_forall fun n => .of_forall fun ω => by
      unfold f
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have he : (∫ z, f (shortfall z) ∂(ν : Measure (Grid.State I))) = 0 := by
    refine tendsto_nhds_unique (hu.tendsto_integral ht)
      ((tendsto_const_nhds (x := (0:ℝ))).congr fun n => ?_)
    refine integral_eq_zero_of_ae ?_ |>.symm
    exact h.nonneg.mono fun ω hω => max_eq_right (neg_nonpos.mpr
      (div_nonneg (hω n) (sqrt_nonneg _)))
  have h0 := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun z => le_max_right _ _) (hu.integrable_limit ht)).mp he
  exact h0.mono fun z hz => neg_nonpos.mp ((le_max_left _ _).trans_eq hz)

/-- Strict positivity of the mean of the limit is intrinsic.
Neither a duplicate name nor a different resolution of the same
reference generates motion at the square-root scale. -/
theorem shortfall_pos_iff (hν : Grid.Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    0 < (∫ z, shortfall z ∂(ν : Measure (Grid.State I))) ↔
      ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference := by
  obtain ⟨_,_,_,_,_,hJ⟩ := joint D a one_pos hiid hi h₂
  have h := follows_leaders D a hiid
  obtain ⟨hs,he⟩ := h.budget hi h₂
  have h₁ := hs.tails.tendsto_integral (h.regret_limit hν hi h₂)
  have h₂' := (bestGain_second D a hiid hi h₂).tails.tendsto_integral
    (bestGain_limit hJ hiid hi one_pos ha h₂)
  rw [tendsto_nhds_unique (h₁.congr he) h₂']
  exact hJ.gain_pos_iff

/-- The local log evidence relative to a minimizing reference has a
vanishing integrable envelope on the square-root scale. -/
theorem relative_small (B : Basin q) (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∃ U : ℕ → Ω → ℝ, (∀ n, Integrable (U n) P) ∧
      Tendsto (fun n => ∫ ω, U n ω ∂P) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |log (B.relative β Xs (n,ω)) / (β * √n)| ≤ U n ω := by
  obtain ⟨Y,hY,hp,hy⟩ := B.uniform_residual_bound hiid hβ hβ
  refine ⟨fun n ω => (|B.penalty n| + Y n ω) / (β * √n),fun n =>
    ((integrable_const _).add (Uniform.integrable hY n)).div_const _, ?_, ?_⟩
  · obtain ⟨C,_,hC⟩ := Uniform.bounded hY
    have hu := (tendsto_const_nhds (x := C)).div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have ht := (B.penalty_div_sqrt.abs.add hu).div_const β
    simp only [abs_zero,add_zero,zero_div,Function.comp_apply] at ht
    refine squeeze_zero (fun n => integral_nonneg fun ω =>
      div_nonneg (add_nonneg (abs_nonneg _) (hp n ω)) (by positivity)) (fun n => ?_) ht
    rw [integral_div,integral_add (integrable_const _) (Uniform.integrable hY n),
      integral_const,probReal_univ,one_smul,abs_div,abs_of_nonneg (sqrt_nonneg _),
      ← add_div,div_div,mul_comm _ β]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl
      ((integral_mono (Uniform.integrable hY n) (Uniform.integrable hY n).abs
        (fun _ => le_abs_self _)).trans (hC n))) (by positivity)
  · filter_upwards [hy] with n hn
    filter_upwards [hn,B.ae_valid hiid] with ω hω hv
    rw [(hv n).log_relative,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ β * √n)]
    exact div_le_div_of_nonneg_right ((abs_add_le ..).trans
      (add_le_add le_rfl (hω _ ⟨le_rfl,le_rfl⟩))) (by positivity)

/-- The joint comparison holds in mean norm. The logarithmic penalties
and the local Watanabe errors are controlled before taking the maximum
over labels. -/
theorem Follows.revision_L1 (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    let Y := fun n ω => ‖revision D a β Xs n ω -
      read (Grid.state (optimalScores D a) Xs b n ω)‖
    (∀ᶠ n in atTop, Integrable (Y n) P) ∧
      Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 0) := by
  intro Y
  choose U hu ht hb using fun i => relative_small (D i) hiid hβ
  let W n ω := ∑ i, U i n ω
  have hw (n) : Integrable (W n) P := integrable_finsetSum _ fun i _ => hu i n
  have hl : Tendsto (fun n => ∫ ω, W n ω ∂P) atTop (𝓝 0) := by
    simpa only [W,integral_finsetSum _ (fun i _ => hu i _),Finset.sum_const_zero]
      using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  let R n ω := |turnover D β Xs n ω - regretScale D a Xs b n ω|
  have hr (n) : Integrable (R n) P :=
    ((turnover_integrable D hiid hi β n).sub ((h.budget hi h₂).1.integrable n)).abs
  let M n ω := W n ω + U a n ω + R n ω
  have hm (n) : Integrable (M n) P := ((hw n).add (hu a n)).add (hr n)
  have hm' : Tendsto (fun n => ∫ ω, M n ω ∂P) atTop (𝓝 0) := by
    have he := (hl.add (ht a)).add (h.mean_tracking ha hi h₂ hβ)
    simp only [add_zero] at he
    refine he.congr fun n => ?_
    rw [← integral_add' (hw n) (hu a n)]
    exact (integral_add ((hw n).add (hu a n)) (hr n)).symm
  have he : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Y n ω ≤ M n ω := by
    filter_upwards [eventually_all.mpr hb,eventually_gt_atTop 0] with n hn hn'
    filter_upwards [h.shortfall n,ae_all_iff.mpr hn,ae_all_iff.mpr fun i =>
      (D i).ae_valid hiid] with ω hh hω hv
    have hp (i) := (abs_nonneg _).trans (hω i)
    have hw' : 0 ≤ W n ω := Finset.sum_nonneg fun i _ => hp i
    have hr' : 0 ≤ R n ω := abs_nonneg _
    unfold Y M
    rw [Prod.norm_def,Prod.snd_sub,Real.norm_eq_abs,Prod.fst_sub]
    refine max_le (le_trans ?_ (le_add_of_nonneg_right hr')) ?_
    · apply (pi_norm_le_iff_of_nonneg (add_nonneg hw' (hp a))).mpr
      intro i
      simp only [revision,read,Grid.state,Prod.smul_fst,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,optimal_sum,Real.norm_eq_abs]
      by_cases hit : i ∈ tied D a
      · have hs : U i n ω ≤ W n ω :=
          Finset.single_le_sum (f := fun j => U j n ω) (fun j _ => hp j) (Finset.mem_univ _)
        rw [ite_eq_left hit,show terminal D a β Xs n ω i - (√n)⁻¹ *
            (fitLog D Xs n ω i - fitLog D Xs n ω a) =
            log ((D i).relative β Xs (n,ω)) / (β * √n) -
            log ((D a).relative β Xs (n,ω)) / (β * √n) by
          simp only [terminal,hit,↓reduceIte,surprise,law,log_posterior,energies,
            (hv a n).energy,(hv i n).energy,fitLog]
          field_simp
          ring]
        exact (abs_sub ..).trans (add_le_add ((hω i).trans hs) (hω a))
      · simpa only [terminal,hit,↓reduceIte,mul_zero,sub_zero,abs_zero]
          using add_nonneg hw' (hp a)
    · exact (congrArg (fun r => |turnover D β Xs n ω - r|) hh.symm).le.trans
        (le_add_of_nonneg_left (add_nonneg hw' (hp a)))
  have hs := (h.leader.second (fair_optimal D a hi h₂)).1
  have hy : ∀ᶠ n in atTop, Integrable (Y n) P := by
    filter_upwards [he] with n hn
    refine (hm n).mono' (((revision_meas D a hiid hi β n).sub
      (continuous_read.measurable.comp_aemeasurable (hs n))).norm.aestronglyMeasurable) ?_
    simpa only [Y,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hn
  exact ⟨hy,squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    ((hy.and he).mono fun n hh => integral_mono_ae hh.1 (hm n) hh.2) hm'⟩

private theorem Second.affine {Y : ℕ → Ω → ℝ} (h : Second P Y) (A K : ℝ) :
    Second P (fun n ω => A + K * Y n ω) := by
  have hc : Second P (fun _ _ => A) :=
    ⟨A^2,fun _ => ⟨memLp_const _,by simp⟩⟩
  have hk : Second P (fun n ω => -K * Y n ω) := by
    obtain ⟨C,hC⟩ := h
    refine ⟨(-K)^2*C,fun n => ⟨(hC n).1.const_mul _,?_⟩⟩
    simp only [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC n).2 (sq_nonneg _)
  simpa only [neg_mul, sub_neg_eq_add] using hc.sub hk

/-- An L¹-small perturbation of a square-integrable comparison
controls every test of at most linear growth. -/
theorem Second.transfer {Y Z E : ℕ → Ω → ℝ} (h : Second P Y)
    (he : ∀ᶠ n in atTop, Integrable (E n) P)
    (hp : ∀ n ω, 0 ≤ E n ω) (ht : Tendsto (fun n => ∫ ω, E n ω ∂P) atTop (𝓝 0))
    {A K : ℝ} (hk : 0 ≤ K)
    (hz : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |Z n ω| ≤ A + K * (Y n ω + E n ω)) :
    AsympUnifIntegrable P Z := by
  intro ε hε
  let F n ω := 2*A + 2*K*Y n ω
  let R n ω := 2*K*E n ω
  have hr (n ω) : 0 ≤ R n ω := mul_nonneg (by positivity) (hp n ω)
  obtain ⟨M,hM⟩ := (h.affine (2*A) (2*K)).tails _ (half_pos hε)
  have hs := ht.const_mul (2*K)
  rw [mul_zero] at hs
  refine ⟨M,?_⟩
  filter_upwards [hM,he,hz,hs.eventually_le_const (half_pos hε)] with n hn hi hu hl
  have hi' : Integrable (R n) P := hi.const_mul _
  have hl' : (∫ ω, R n ω ∂P) ≤ ε/2 := by rwa [show (∫ ω, R n ω ∂P) =
    2*K*∫ ω, E n ω ∂P from integral_const_mul ..]
  have hh := add_le_add hn (ENNReal.ofReal_le_ofReal hl')
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves,
    ofReal_integral_eq_lintegral_ofReal hi' (.of_forall (hr n))] at hh
  refine le_trans ?_ hh
  unfold tailExpectation
  rw [← lintegral_add_right' _ hi'.aemeasurable.ennreal_ofReal]
  refine lintegral_mono_ae ?_
  filter_upwards [hu] with ω hw
  by_cases hy : M < |Z n ω|
  · rw [indicator_of_mem (show ω ∈ {ω | M < |Z n ω|} from hy)]
    change ‖Z n ω‖ₑ ≤ {ω | M < |F n ω|}.indicator (fun ω => ‖F n ω‖ₑ) ω +
      ENNReal.ofReal (R n ω)
    rw [Real.eNorm_eq_ofReal_abs]
    have hx : 2*|Z n ω| ≤ F n ω + R n ω := by unfold F R; linarith
    by_cases hf : M < |F n ω|
    · rw [indicator_of_mem (show ω ∈ {ω | M < |F n ω|} from hf),
        Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_add (abs_nonneg _) (hr n ω)]
      exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (Z n ω),le_abs_self (F n ω)])
    rw [indicator_of_notMem (show ω ∉ {ω | M < |F n ω|} from hf),zero_add]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (F n ω)])
  rw [indicator_of_notMem (show ω ∉ {ω | M < |Z n ω|} from hy)]
  exact zero_le

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem read_norm (z : Grid.State I) : ‖read z‖ ≤ 2 * ‖z‖ := by
  obtain ⟨i,_,he⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty z.1
  rw [Prod.norm_def, read, Prod.norm_def, two_mul]
  refine max_le (le_add_of_le_of_nonneg (le_max_left _ _) (by positivity)) ?_
  simp only [shortfall,he,Real.norm_eq_abs]
  refine (abs_sub ..).trans (add_le_add ?_ (le_max_right ..))
  exact le_trans (norm_le_pi_norm z.1 i) (le_max_left ..)

/-- Joint convergence of expectations for every continuous bill
growing at most linearly in terminal log odds and cumulative KL.
No moments beyond those needed for the score CLT are required. -/
theorem revision_expectation (hν : Grid.Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    {f : Grid.State I → ℝ} (hf : Continuous f) {A K : ℝ} (hk : 0 ≤ K)
    (hg : ∀ z, |f z| ≤ A + K * ‖z‖) :
    Integrable (fun z => f (read z)) (ν : Measure (Grid.State I)) ∧
      Tendsto (fun n => ∫ ω, f (revision D a β Xs n ω) ∂P) atTop
        (𝓝 (∫ z, f (read z) ∂(ν : Measure (Grid.State I)))) := by
  have h := follows_leaders D a hiid
  have hw := (revision_of_limit hν hiid ha hi h₂ hβ).continuous_comp hf
  have hs := (h.leader.second (fair_optimal D a hi h₂)).2.affine 0 2
  obtain ⟨he,ht⟩ := h.revision_L1 ha hi h₂ hβ
  have hu : AsympUnifIntegrable P (fun n ω => f (revision D a β Xs n ω)) := by
    refine hs.transfer (A := A) he (fun _ _ => norm_nonneg _) ht hk
      (.of_forall fun n => .of_forall fun ω => (hg _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hk)))
    rw [zero_add, add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (read_norm _))
  exact ⟨hu.integrable_limit hw,hu.tendsto_integral hw⟩

end Law

end Rati.SLT.Phase.Basin.Ensemble
