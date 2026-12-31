/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Turnover
import RatiSLT.Analytic.Blocks
import Mathlib.MeasureTheory.Measure.Prokhorov
import RatiSLT.Phase.ReadoutThreshold

/-!
# A block law for predictable strategies

The limit is described by deterministic recursion on probability
measures. One step adds a fresh vector of scores and credits a scalar
account using the previous scores. Fixing the number of steps and
increasing observations per step replaces increments by independent
draws from the multivariate CLT, even for singular covariance.

A diagonal compactness argument identifies the limit as the number
of steps grows. It needs an approximation only for histories long
compared to the number of steps.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble.Grid

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential
variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E]

section Diagonal

def push {Y : Ω → E} (hY : AEMeasurable Y P) : ProbabilityMeasure E :=
  ⟨P.map Y,(Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance⟩

variable {Y : ℕ → Ω → E} {W : ℕ → ℕ → Ω → E} {ν : ℕ → ProbabilityMeasure E}

theorem weak_id [TopologicalSpace E] [BorelSpace E] (hy : ∀ n, AEMeasurable (Y n) P)
    (μ : ProbabilityMeasure E) :
    TendstoInDistribution Y atTop id (fun _ => P) (μ : Measure E) ↔
      Tendsto (fun n => push (hy n)) atTop (𝓝 μ) := by
  have he : push (aemeasurable_id (μ := (μ : Measure E))) = μ :=
    Subtype.ext Measure.map_id
  exact ⟨fun h => he ▸ (show Tendsto (fun n => push (hy n)) atTop
    (𝓝 (push (aemeasurable_id (μ := (μ : Measure E))))) from h.tendsto),
    fun h => ⟨hy,aemeasurable_id, by
      change Tendsto (fun n => push (hy n)) atTop
        (𝓝 (push (aemeasurable_id (μ := (μ : Measure E)))))
      rwa [he]⟩⟩

variable [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- A first moment estimate for the entire state gives precompactness. -/
theorem compact [ProperSpace E] (hy : ∀ n, AEMeasurable (Y n) P)
    {C : ℝ} (hi : ∀ n, Integrable (fun ω => ‖Y n ω‖) P)
    (hb : ∀ n, ∫ ω, ‖Y n ω‖ ∂P ≤ C) :
    IsCompact (closure (range (fun n => push (hy n)))) := by
  refine isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_)
  intro ε hε
  obtain ⟨r,hr,hr',hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hpos := ENNReal.ofReal_pos.mp hr'
  let M := (|C|+1)/r
  have hp : 0 < M := by unfold M; positivity
  refine ⟨Metric.closedBall 0 M, isCompact_closedBall .., ?_⟩
  rintro μ ⟨ν,⟨n,rfl⟩,rfl⟩
  change P.map (Y n) _ ≤ _
  rw [Measure.map_apply_of_aemeasurable (hy n) measurableSet_closedBall.compl]
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr ?_ |>.trans hrε.le
  have hh := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => norm_nonneg (Y n ω)) (hi n) M
  have he : C ≤ M * r := by
    unfold M
    rw [div_mul_cancel₀ _ hpos.ne']
    linarith [le_abs_self C]
  refine le_trans (measureReal_mono ?_) (le_of_mul_le_mul_left
    (hh.trans ((hb n).trans he)) hp)
  simpa [subset_def, Metric.mem_closedBall] using fun ω (h : M < ‖Y n ω‖) => h.le

/-- If each fixed discretization has a limit and the coupled error
vanishes as resolution increases, all subsequential limits agree.
Only the original laws have to be known tight. -/
theorem identify (hy : ∀ n, AEMeasurable (Y n) P)
    (hw : ∀ k n, AEMeasurable (W k n) P)
    (hc : IsCompact (closure (range (fun n => push (hy n)))))
    (hf : ∀ k, 0 < k → TendstoInDistribution (W k) atTop id
      (fun _ => P) (ν k : Measure E))
    (hd : ∀ φ : ℕ → ℕ, (∀ᶠ k in atTop, k*k ≤ φ k) →
      TendstoInMeasure P (fun k => W k (φ k) - Y (φ k)) atTop 0) :
    ∃ μ : ProbabilityMeasure E, Tendsto ν atTop (𝓝 μ) ∧
      TendstoInDistribution Y atTop id (fun _ => P) (μ : Measure E) := by
  let : MetricSpace (ProbabilityMeasure E) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure E)
  let u n := push (hy n)
  let v k n := push (hw k n)
  have hu (n) : u n ∈ closure (range u) := subset_closure (mem_range_self _)
  have key {μ : ProbabilityMeasure E} {φ : ℕ → ℕ}
      (hφ : Tendsto φ atTop atTop) (ht : Tendsto (u ∘ φ) atTop (𝓝 μ)) :
      Tendsto ν atTop (𝓝 μ) := by
    let δ (k : ℕ) := 1/((k:ℝ)+1)
    have hs (k : ℕ) : ∃ j, k ≤ j ∧ k*k ≤ φ j ∧ (0 < k → dist (v k (φ j)) (ν k) < δ k) := by
      by_cases hk : 0 < k
      · have hv := ((weak_id (hw k) _).mp (hf k hk)).comp hφ
        obtain ⟨j,hj,h₀,h₁⟩ := ((eventually_ge_atTop k).and
          ((hφ.eventually_ge_atTop (k*k)).and
            (Metric.tendsto_nhds.mp hv (δ k) (by unfold δ; positivity)))).exists
        exact ⟨j,hj,h₀,fun _ => h₁⟩
      · obtain ⟨j,hj,h₀⟩ := ((eventually_ge_atTop k).and (hφ.eventually_ge_atTop (k*k))).exists
        exact ⟨j,hj,h₀,fun hp => False.elim (hk hp)⟩
    choose ψ hψ h₀ h₁ using hs
    let τ := φ ∘ ψ
    have hx : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
    have hY : TendstoInDistribution (fun k => Y (τ k)) atTop id (fun _ => P)
        (μ : Measure E) :=
      (weak_id (fun k => hy (τ k)) μ).mpr (ht.comp hx)
    have hW := tendstoInDistribution_of_tendstoInMeasure_sub (fun k => W k (τ k)) _ hY
      (hd τ (.of_forall h₀)) (fun k => hw k (τ k))
    have hv := (weak_id (fun k => hw k (τ k)) μ).mp hW
    have hdv : Tendsto (fun k => dist (ν k) (v k (τ k))) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0] with k hk
      rw [dist_comm]
      exact (h₁ k hk).le
    rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
    have hz := hdv.add hv
    rw [add_zero] at hz
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => dist_triangle (ν k) (v k (τ k)) μ) hz
  obtain ⟨μ,_,φ,hφ,hμ⟩ := hc.tendsto_subseq hu
  have hn := key hφ.tendsto_atTop hμ
  refine ⟨μ,hn,(weak_id hy μ).mpr (Filter.tendsto_of_subseq_tendsto fun ψ hψ => ?_)⟩
  obtain ⟨ρ,_,θ,hθ,hρ⟩ := hc.tendsto_subseq (x := u ∘ ψ) fun n => hu _
  have he := tendsto_nhds_unique hn (key (hψ.comp hθ.tendsto_atTop) hρ)
  exact ⟨θ,he.symm ▸ hρ⟩

end Diagonal

section Markov

open Blocks

variable {X F : Type*} [mx : MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace F] [TopologicalSpace F]
  [BorelSpace F] [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F]
  {G : X → E} {update : F × E → F} {μ : ProbabilityMeasure E}

/-- A deterministic recursion on laws, fed by independent increments. -/
def evolve (μ : ProbabilityMeasure E) (update : F × E → F) (y : F) :
    ℕ → ProbabilityMeasure F
  | 0 => ⟨Measure.dirac y,inferInstance⟩
  | k+1 => ((evolve μ update y k).prod μ).map update

/-- Run k steps on disjoint blocks of b real observations per step. -/
def iterate (G : X → E) (Xs : ℕ → Ω → X) (update : F × E → F) (y : F)
    (b : ℕ) : ℕ → Ω → F
  | 0 => fun _ => y
  | k+1 => fun ω => update (iterate G Xs update y b k ω, sample G Xs (k*b) b ω)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem sample_past (hiid : IsIIDSample q Xs P) (hg : Measurable G) (k b : ℕ) :
    Measurable[past hiid (k+b)] (sample G Xs k b) :=
  (Finset.measurable_fun_sum _ fun _i hi =>
    hg.comp (observed hiid (Nat.add_lt_add_left (Finset.mem_range.mp hi) k))).const_smul _

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] [TopologicalSpace.PseudoMetrizableSpace F]
    [SecondCountableTopology F] [TopologicalSpace F] [BorelSpace F] in
theorem after (hiid : IsIIDSample q Xs P) (hg : Measurable G) (k b : ℕ)
    {f : Ω → F} (hf : Measurable[past hiid k] f) :
    IndepFun f (sample G Xs k b) P := by
  let u (k : ℕ) := ⨆ j ∈ {j | k ≤ j}, MeasurableSpace.comap (Xs j) mx
  have hh : Indep (past hiid k) (u k) P :=
    indep_iSup_of_disjoint (fun j => (hiid.measurePreserving j).measurable.comap_le)
      hiid.indep (disjoint_left.mpr fun j hj hk => (show j < k from hj).not_ge hk)
  have hm (i) : Measurable[u k] (Xs (k+i)) :=
    measurable_iff_comap_le.mpr (le_iSup₂_of_le (k+i) (Nat.le_add_right k i) le_rfl)
  have hu : Measurable[u k] (sample G Xs k b) :=
    (Finset.measurable_fun_sum _ fun i _ => hg.comp (hm i)).const_smul _
  exact indep_of_indep_of_le hh hf.comap_le hu.comap_le

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] [TopologicalSpace.PseudoMetrizableSpace F]
    [SecondCountableTopology F] in
theorem iterate_past (hiid : IsIIDSample q Xs P) (hg : Measurable G)
    (hu : Continuous update) (y : F) (b k : ℕ) :
    Measurable[past hiid (k*b)] (iterate G Xs update y b k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    rw [Nat.succ_mul]
    exact hu.measurable.comp
      ((ih.mono ((past hiid).mono (Nat.le_add_right _ _)) le_rfl).prodMk
        (sample_past hiid hg (k*b) b))

/-- Fixed block count. Only a single block CLT and continuity of the
one-step recursion are needed. -/
theorem fixed (hiid : IsIIDSample q Xs P) (hg : Measurable G)
    (hu : Continuous update) (y : F)
    (ht : TendstoInDistribution (sample G Xs 0) atTop id (fun _ => P) (μ : Measure E))
    (k : ℕ) : TendstoInDistribution (fun b => iterate G Xs update y b k)
      atTop id (fun _ => P) (evolve μ update y k : Measure F) := by
  let Z (k b : ℕ) := iterate G Xs update y b k
  have hm (k b) : Measurable (Z k b) :=
    (iterate_past hiid hg hu y b k).mono ((past hiid).le _) le_rfl
  induction k with
  | zero =>
    refine (weak_id (fun b => (hm 0 b).aemeasurable) _).mpr (tendsto_const_nhds.congr fun b => ?_)
    apply Subtype.ext
    change Measure.dirac y = P.map (fun _ => y)
    rw [Measure.map_const,measure_univ,one_smul]
  | succ k ih =>
    let W b ω := (Z k b ω, sample G Xs (k*b) b ω)
    have hw (b) : AEMeasurable (W b) P :=
      ((hm k b).prodMk (measurable_sample hiid hg _ _)).aemeasurable
    have hj : TendstoInDistribution W atTop id (fun _ => P)
        ((evolve μ update y k).prod μ : Measure (F × E)) := by
      have hu' := (weak_id (fun b => (hm k b).aemeasurable) (evolve μ update y k)).mp ih
      have hv := (weak_id (fun b => (measurable_sample hiid hg 0 b).aemeasurable) μ).mp ht
      refine (weak_id hw ((evolve μ update y k).prod μ)).mpr
        ((ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
          (hu'.prodMk_nhds hv)).congr fun b => ?_)
      apply Subtype.ext
      change (P.map (Z k b)).prod (P.map (sample G Xs 0 b)) = P.map (W b)
      have hi := after hiid hg (k*b) b (iterate_past hiid hg hu y b k)
      unfold W Z
      rw [hi.map_prod_eq_prod_map_map (hm k b).aemeasurable
        (measurable_sample hiid hg _ _).aemeasurable, shift_map hiid hg (k*b)]
    have hh := hj.continuous_comp hu
    refine ⟨hh.forall_aemeasurable,aemeasurable_id,hh.tendsto.mono_right ?_⟩
    refine le_of_eq (congrArg _ (Subtype.ext ?_))
    exact Measure.map_id.symm

end Markov

section Weights

open Blocks Learning

variable {I X : Type*} [Fintype I] [Nonempty I]
  [mx : MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {G : X → I → ℝ} {μ : ProbabilityMeasure (I → ℝ)}

/-- The vector of cumulative scores paired with the cumulative
score of a predictable mixture. -/
abbrev State (I : Type*) := (I → ℝ) × ℝ

def scores (G : X → I → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, G (Xs k ω)

def earned (G : X → I → ℝ) (Xs : ℕ → Ω → X) (u : ℕ → Ω → ProbDist I ℝ)
    (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, ∑ i, u k ω i * G (Xs k ω) i

def state (G : X → I → ℝ) (Xs : ℕ → Ω → X) (u : ℕ → Ω → ProbDist I ℝ)
    (n : ℕ) (ω : Ω) : State I :=
  (√n)⁻¹ • (scores G Xs n ω, earned G Xs u n ω)

/-- Smoothly follow the leaders, holding weights fixed for b dates.
Temperature here only defines the auxiliary comparison process. -/
def frozen (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b k : ℕ) (ω : Ω) :=
  posterior (-((√b)⁻¹ • scores G Xs (k/b*b) ω))

def step (x : State I × (I → ℝ)) : State I :=
  (x.1.1 + x.2, x.1.2 + ∑ i, posterior (-x.1.1) i * x.2 i)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem smooth : Continuous (step (I := I)) := by
  have hp := ReadoutThreshold.continuous_posterior (I := I)
  have hu : Continuous (fun x : State I × (I → ℝ) => (posterior (-x.1.1)).prob) :=
    hp.comp continuous_fst.fst.neg
  exact (continuous_fst.fst.add continuous_snd).prodMk
    (continuous_fst.snd.add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hu).mul ((continuous_apply i).comp continuous_snd)))

/-- Canonical law after k updates, rescaled to unit horizon. -/
def chain (μ : ProbabilityMeasure (I → ℝ)) (k : ℕ) :=
  (evolve μ step 0 k).map (fun y => (√k)⁻¹ • y)

/-- Use only complete blocks and keep the full horizon in the denominator. -/
def approx (G : X → I → ℝ) (Xs : ℕ → Ω → X) (k n : ℕ) (ω : Ω) : State I :=
  let b := n / k
  (√n)⁻¹ • (scores G Xs (k*b) ω, earned G Xs (frozen G Xs b) (k*b) ω)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Nonempty I] [Fintype I] in
theorem scores_past (hiid : IsIIDSample q Xs P) (hg : Measurable G) (n : ℕ) :
    Measurable[past hiid n] (scores G Xs n) :=
  Finset.measurable_fun_sum _ fun _ hk => hg.comp (observed hiid (Finset.mem_range.mp hk))

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem frozen_stake (hiid : IsIIDSample q Xs P) (hg : Measurable G) (b : ℕ) (i : I) :
    Stake hiid (fun k ω => frozen G Xs b k ω i) := by
  refine ⟨fun k => ?_, fun _ _ => ⟨(frozen ..).nonneg _,(frozen ..).le_one _⟩⟩
  have hm := (scores_past hiid hg (k/b*b)).mono ((past hiid).mono (Nat.div_mul_le_self _ _))
    le_rfl
  have hc : Continuous (fun x : I → ℝ => posterior (-((√b)⁻¹ • x)) i) :=
    (continuous_apply i).comp (ReadoutThreshold.continuous_posterior.comp
      (continuous_id.const_smul (√b)⁻¹).neg)
  exact (hc.measurable.comp hm).aestronglyMeasurable

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [MeasurableSpace X] m in
theorem iterate_state (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b k : ℕ) (ω : Ω) :
    iterate G Xs step 0 b k ω = (√b)⁻¹ •
      (scores G Xs (k*b) ω, earned G Xs (frozen G Xs b) (k*b) ω) := by
  induction k with
  | zero => simp [iterate,scores,earned]; rfl
  | succ k ih =>
    have hh (j : ℕ) (hj : j < b) :
        frozen G Xs b (k*b+j) ω = posterior (-((√b)⁻¹ • scores G Xs (k*b) ω)) := by
      have hb := Nat.zero_lt_of_lt hj
      rw [frozen,Nat.mul_comm k b,Nat.mul_add_div hb,Nat.div_eq_of_lt hj,Nat.add_zero,
        Nat.mul_comm]
    simp only [iterate,ih,Nat.succ_mul]
    apply Prod.ext
    · simp only [step, Prod.smul_fst,scores,Finset.sum_range_add, sample,smul_add]
    · simp only [step,Prod.smul_snd,Prod.smul_fst,earned,Finset.sum_range_add, sample,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul,mul_add]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hh j (Finset.mem_range.mp hj)]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem lengths {k : ℕ} (hk : 0 < k) : Tendsto (fun n : ℕ => n / k) atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (b*k)).mono fun _ =>
    (Nat.le_div_iff_mul_le hk).mpr

theorem ratio {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => √(↑(n/k):ℝ) / √n) atTop (𝓝 (√(k:ℝ))⁻¹) := by
  suffices ht : Tendsto (fun n : ℕ => (↑(n/k):ℝ) / n) atTop (𝓝 (k:ℝ)⁻¹) by
    simpa only [sqrt_inv,sqrt_div (Nat.cast_nonneg _)] using ht.sqrt
  have h : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (tendsto_const_nhds (x := (k:ℝ)⁻¹)).sub h
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : (n:ℝ) ≤ k * ((↑(n/k):ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ n hk).le
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : k * (↑(n/k):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n k
    field_simp
    linarith

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [MeasurableSpace X] m in
theorem approx_eq (G : X → I → ℝ) (Xs : ℕ → Ω → X) (k n : ℕ) (ω : Ω) :
    approx G Xs k n ω = (√(↑(n/k):ℝ) / √n) • iterate G Xs step 0 (n/k) k ω := by
  rw [iterate_state,smul_smul]
  unfold approx
  dsimp only
  by_cases h : n/k = 0
  · simp [h,scores,earned]
  · have hp : (√(↑(n/k):ℝ)) ≠ 0 := by positivity
    rw [div_eq_mul_inv, mul_right_comm,mul_inv_cancel₀ hp,one_mul]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem approx_meas (hiid : IsIIDSample q Xs P) (hg : Measurable G)
    (k n : ℕ) : Measurable (approx G Xs k n) := by
  rw [funext (approx_eq G Xs k n)]
  exact ((iterate_past hiid hg smooth 0 (n/k) k).mono ((past hiid).le _)
    le_rfl).const_smul (√(↑(n/k):ℝ) / √n)

/-- Weak limit of the smooth account on the k-block grid. The last
incomplete block is omitted, without conditioning on its length. -/
theorem approx_limit (hiid : IsIIDSample q Xs P) (hg : Measurable G)
    (ht : TendstoInDistribution (sample G Xs 0) atTop id (fun _ => P) (μ : Measure (I → ℝ)))
    {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution (approx G Xs k) atTop id (fun _ => P)
      (chain μ k : Measure (State I)) := by
  have hu := scalar (along (fixed hiid hg smooth 0 ht k) (lengths hk)) (ratio hk)
  have hf : Continuous (fun p : State I × ℝ => p.2 • p.1) := continuous_snd.smul continuous_fst
  have hh := (hu.continuous_comp hf).congr (Y := approx G Xs k)
    (fun n => .of_forall fun ω => (approx_eq G Xs k n ω).symm) EventuallyEq.rfl
  refine ⟨hh.forall_aemeasurable,aemeasurable_id,hh.tendsto.mono_right ?_⟩
  exact le_of_eq (congrArg _ (Subtype.ext Measure.map_id.symm))

end Weights

end Rati.SLT.Phase.Basin.Ensemble.Grid
