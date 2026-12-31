/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Margins
import RatiSLT.Phase.Pooling
import RatiSLT.Phase.GaussianProducts

/-!
# Exact comparison of arbitrary singular evidence pools

The two families can have different parameter dimensions, different
optimal distributions and arbitrary log budgets. For each denominator
component, form all centered contrasts with the numerator components.
A vector is feasible precisely when it satisfies every almost sure
linear relation of these contrasts. All inequalities in the final
test are deterministic. At no step is an independent Gaussian drawn
for each local model.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Topology Set Real SingularLearningTheory
open scoped ProbabilityTheory

variable {X I J Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X}

namespace Pool

variable {f : J → X → ℝ}

private theorem atomless [Finite J] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z : Ω' → J → ℝ} (hiid : IsIIDSample q Xs P)
    (ht : TendstoInDistribution (fluctuation f Xs) atTop Z (fun _ => P) Q)
    (j : J) (hm : Measurable (f j)) (h₂ : MemLp (f j) 2 q)
    (hc : ∫ x, f j x ∂q = 0) (h : ¬ f j =ᵐ[q] 0) (t : ℝ) :
    Q {ω | Z ω j = t} = 0 := by
  have hv : 0 < Var[f j; q] := by
    by_contra! hn
    have he := ae_eq_integral_of_variance_eq_zero h₂
      (le_antisymm hn (variance_nonneg _ _))
    rw [hc] at he
    exact h he
  have h₁ := ht.continuous_comp (continuous_apply j)
  have h₂' := centered_clt hm h₂ hiid
  simp only [hc,mul_zero,sub_zero] at h₂'
  have he := tendstoInDistribution_unique _ h₁ h₂'
  rw [Measure.map_id] at he
  have hz := gaussianReal_absolutelyContinuous 0 (toNNReal_pos.mpr hv).ne' (measure_singleton t)
  rw [← he,Measure.map_apply_of_aemeasurable h₁.aemeasurable_limit
    (measurableSet_singleton _)] at hz
  exact hz

open Coordinates in
/-- A simultaneous finite-dimensional limit. Coordinates may coincide,
be deterministic, or have singular covariance. -/
theorem gaussian_limit [Finite J] (hiid : IsIIDSample q Xs P)
    (hm : ∀ j, Measurable (f j)) (h₂ : ∀ j, MemLp (f j) 2 q)
    (hc : ∀ j, ∫ x, f j x ∂q = 0) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
      (Z : Ω' → J → ℝ), TendstoInDistribution (fluctuation f Xs) atTop Z (fun _ => P) Q ∧
      HasGaussianLaw Z Q ∧ (∀ j, ∫ ω, Z ω j ∂Q = 0) ∧
      ∀ i j, cov[fun ω => Z ω i, fun ω => Z ω j; Q] = cov[f i, f j; q] := by
  let := Fintype.ofFinite J
  obtain ⟨Ω',mΩ',Q,hQ,⟨E⟩⟩ := convergence_of_empirical_process q
    (range (point (I := J))) (finite_range _).isCompact 2 ⟨0,by norm_num⟩ (linear f)
    (Coordinates.measurable hm) (ae_of_all _ fun x => (Coordinates.continuous f x).continuousOn)
    (Coordinates.analytic h₂) Xs P hiid
  let Z (ω : Ω') (j : J) := E.Ψlim ω (atIndex j)
  have ht : TendstoInDistribution (fluctuation f Xs) atTop Z (fun _ => P) Q :=
    fluctuation_limit hc E
  have hg : IsGaussian (Q.map Z) := by
    let e := Fintype.equivFin J
    let L := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) e.symm).symm
    apply (isGaussian_map_equiv_iff L).mp
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
      ht.aemeasurable_limit]
    exact E.gaussian _ (atIndex ∘ e.symm)
  have hv (i j) : cov[fun ω => Z ω i, fun ω => Z ω j; Q] = cov[f i,f j; q] := by
    simpa only [Z,atIndex_apply] using E.cov (atIndex i) (atIndex j)
  exact ⟨Ω', mΩ', Q, hQ, Z, ht, ⟨ht.aemeasurable_limit, hg⟩,
    fun j => E.mean_zero (atIndex j), hv⟩

/-- Orthogonal centered statistics have a product Gaussian limit.
The observations inside a single draw need not be independent. -/
theorem independent_limit [Fintype J] (hiid : IsIIDSample q Xs P)
    (hm : ∀ j, Measurable (f j)) (h₂ : ∀ j, MemLp (f j) 2 q)
    (hc : ∀ j, ∫ x, f j x ∂q = 0) (ho : ∀ i j, i ≠ j → cov[f i, f j; q] = 0) :
    TendstoInDistribution (fluctuation f Xs) atTop id (fun _ => P)
      (Measure.pi fun j => gaussianReal 0 Var[f j; q].toNNReal) := by
  obtain ⟨Ω',_,Q,_,Z,ht,hg,_,hv⟩ := gaussian_limit hiid hm h₂ hc
  have hi : iIndepFun (fun j ω => Z ω j) Q :=
    hg.iIndepFun_of_covariance_eq_zero fun i j h => (hv i j).trans (ho i j h)
  have he : Q.map Z = Measure.pi (fun j => gaussianReal 0 Var[f j; q].toNNReal) := by
    refine (hi.map_fun_eq_pi_map (fun j => (ht.continuous_comp
      (continuous_apply j)).aemeasurable_limit)).trans ?_
    congr 1
    funext j
    have h := centered_clt (hm j) (h₂ j) hiid
    simp only [hc j, mul_zero, sub_zero] at h
    exact (tendstoInDistribution_unique _ (ht.continuous_comp (continuous_apply j)) h).trans
      Measure.map_id
  refine ⟨ht.forall_aemeasurable, aemeasurable_id, ?_⟩
  exact ht.tendsto.mono_right (le_of_eq (congrArg _ (Subtype.ext
    (he.trans Measure.map_id.symm))))

/-- Exact criterion for arbitrary margins and one common temperature
schedule, using the joint Wat09 empirical process of square-integrable
centered statistics. The right side contains no random sample. -/
theorem empirical_iff [Fintype J] (hiid : IsIIDSample q Xs P)
    (hm : ∀ j, Measurable (f j)) (h₂ : ∀ j, MemLp (f j) 2 q)
    (hc : ∀ j, ∫ x, f j x ∂q = 0) (a : ℕ → J → ℝ) (b : ℕ → ℝ) :
    Wins P (fun x j => a x.1 j + loading q f b x.1 j * fluctuation f Xs x.1 x.2 j) ↔
    Covers (directions q f) a (loading q f b) := by
  obtain ⟨Ω',_,Q,_,Z,ht,hg,hz,hv⟩ := gaussian_limit hiid hm h₂ hc
  have hs : (Q.map Z).support = directions q f := Set.ext fun z =>
    Gaussian.support_iff hg.isGaussian_map ht.aemeasurable_limit hz h₂ hc hv z
  rw [← hs]
  refine wins_iff ht (loading_nonneg b) fun j => ?_
  by_cases he : f j =ᵐ[q] 0
  · exact .inl fun n => by simp [loading,he]
  exact .inr (atomless hiid ht j (hm j) (h₂ j) (hc j) he)

end Pool

namespace Basin

variable (B : Basin q) (E : J → Basin q)

/-- Center the reference likelihood contrasts for a single opponent B. -/
def centered (j : J) (x : X) := (E j).contrast B x - (B.loss - (E j).loss)

theorem centered_mean (hB : Integrable B.reference q)
    (he : ∀ j, Integrable (E j).reference q) (h₂ : ∀ j, MemLp ((E j).contrast B) 2 q)
    (j : J) : ∫ x, centered B E j x ∂q = 0 := by
  unfold centered
  rw [integral_sub ((h₂ j).integrable (by norm_num)) (integrable_const _),
    contrast_mean _ _ (he j) hB,integral_const]
  simp

/-- Signed extensive and singular penalty gap at the effective scale.
The first argument is a deterministic budget relative to the opponent. -/
def advantage (b : ℕ → ℝ) (a : ℕ → J → ℝ) (n : ℕ) (j : J) :=
  a n j + (B.profile 1).realScore (n * b n) - ((E j).profile 1).realScore (n * b n)

/-- The deterministic test for the whole family E to beat B. -/
def Covers [Fintype J] (b : ℕ → ℝ) (a : ℕ → J → ℝ) : Prop :=
  Pool.Covers (Pool.directions q (centered B E))
    (advantage B E b a) (Pool.loading q (centered B E) b)

variable {b : ℕ → ℝ}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
private theorem relative_approximation (hiid : IsIIDSample q Xs P)
    (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop) (j : J) :
    ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      B.approximation (b n) (n * b n) Xs (n, ω) -
        (E j).approximation (b n) (n * b n) Xs (n, ω) =
      (B.profile 1).realScore (n * b n) - ((E j).profile 1).realScore (n * b n) +
        Pool.loading q (centered B E) b n j * Pool.fluctuation (centered B E) Xs n ω j := by
  filter_upwards [ht.eventually_gt_atTop 1,eventually_gt_atTop 0] with n hn hn'
  filter_upwards [Pool.loading_ae (f := centered B E) hiid b j] with ω hw
  have hp := pos_of_mul_pos_right (one_pos.trans hn) (Nat.cast_nonneg _)
  rw [hw n,abs_of_pos hp,approximation,approximation,B.log_scale hn,(E j).log_scale hn]
  simp only [Pool.fluctuation,centered,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,contrast_sum]
  rw [mul_assoc (b n) (√n),mul_inv_cancel_left₀ (by positivity)]
  ring

/-- Adaptive, tight perturbations of the free energies are harmless.
The deterministic budget may vary by component, with no monotonicity
or growth assumptions. -/
theorem wins_iff [Fintype J] [Nonempty J] (hiid : IsIIDSample q Xs P)
    (hB : Integrable B.reference q)
    (he : ∀ j, Integrable (E j).reference q) (h₂ : ∀ j, MemLp ((E j).contrast B) 2 q)
    (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    {F : ℕ × Ω → ℝ} {G : ℕ × Ω → J → ℝ}
    (hf : B.TracksEnergy P Xs b F) (hg : ∀ j, (E j).TracksEnergy P Xs b (fun x => G x j))
    (a : ℕ → J → ℝ) :
    Pool.Wins P (fun x j => a x.1 j + F x - G x j) ↔ B.Covers E b a := by
  have hm (j) : Measurable (centered B E j) :=
    ((E j).measurable_reference.sub B.measurable_reference).sub measurable_const
  have hl (j) : MemLp (centered B E j) 2 q := (h₂ j).sub (memLp_const _)
  unfold Covers
  rw [← Pool.empirical_iff hiid hm hl (B.centered_mean E hB he h₂)]
  refine Pool.wins_congr fun j => (Tight.sub hf (hg j)).congr ?_
  refine eventually_of_ae ?_
  filter_upwards [B.relative_approximation E hiid ht j] with n hn
  filter_upwards [hn] with ω hw
  simp only [advantage]
  linarith

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  (D : I → Basin q)

omit [Fintype I] [Nonempty I] in
private theorem tracks_fixed (hiid : IsIIDSample q Xs P)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    (v : I → ℝ) (i : I) :
    (D i).TracksEnergy P Xs b (fun x => (energies D (b x.1) Xs x + priorCorrection v) i) :=
  (D i).tracks_energy hiid hb ht (V := fun _ => priorCorrection v i)
    (Tight.bounded (K := |priorCorrection v i|) (Eventually.of_forall fun _ => le_rfl))

omit [IsProbabilityMeasure q] in
private theorem pool_ratio {u : J → ℝ} {v : I → ℝ}
    (hiid : IsIIDSample q Xs P) (hu : ∀ j, 0 < u j) (hv : ∀ i, 0 < v i)
    (b : ℕ → ℝ) :
    (fun x => pooledEvidence E u (b x.1) Xs x.1 x.2 /
      pooledEvidence D v (b x.1) Xs x.1 x.2) =ᶠ[inProbability P]
    (fun x => evidenceRatio (energies D (b x.1) Xs x + priorCorrection v)
      (energies E (b x.1) Xs x + priorCorrection u)) := by
  refine eventually_of_ae (Eventually.of_forall fun n => ?_)
  filter_upwards [ae_pooledEvidence E hu hiid (b n) n,ae_pooledEvidence D hv hiid (b n) n]
    with ω hl hr
  simp only [hl,hr,evidenceRatio_eq]

/-- Exact comparison of arbitrary finite families with fixed positive
prior weights, even in the absence of any pairing. Interchanging the
families and negating d tests the opposite preference. -/
theorem pool_comparison (hiid : IsIIDSample q Xs P)
    (hd : ∀ i, Integrable (D i).reference q) (he : ∀ j, Integrable (E j).reference q)
    (h₂ : ∀ i j, MemLp ((E j).contrast (D i)) 2 q)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    {u : J → ℝ} {v : I → ℝ} (hu : ∀ j, 0 < u j) (hv : ∀ i, 0 < v i) (d : ℕ → ℝ) :
    Tendsto (fun x => exp (d x.1) * (pooledEvidence E u (b x.1) Xs x.1 x.2 /
        pooledEvidence D v (b x.1) Xs x.1 x.2)) (inProbability P) atTop ↔
      ∀ i, (D i).Covers E b (fun n _ => d n) := by
  have hh := pool_ratio E D hiid hu hv b
  refine Iff.trans ?_ ((Pool.ratio_iff (P := P)
    (fun x => energies D (b x.1) Xs x + priorCorrection v)
    (fun x => energies E (b x.1) Xs x + priorCorrection u) d).trans ?_)
  · exact tendsto_congr' (hh.mono fun x hx => congrArg (exp (d x.1) * ·) hx)
  refine forall_congr' fun i => ?_
  exact (D i).wins_iff E hiid (hd i) he (h₂ i) ht (tracks_fixed D hiid hb ht v i)
    (tracks_fixed E hiid hb ht u) (fun n _ => d n)

/-- The same test works with time-dependent prior multipliers. Only
the log ratios appear, and they need not be bounded. -/
theorem moving_comparison (hiid : IsIIDSample q Xs P)
    (hd : ∀ i, Integrable (D i).reference q) (he : ∀ j, Integrable (E j).reference q)
    (h₂ : ∀ i j, MemLp ((E j).contrast (D i)) 2 q)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    {u : ℕ → J → ℝ} {v : ℕ → I → ℝ} (hu : ∀ᶠ n in atTop, ∀ j, 0 < u n j)
    (hv : ∀ᶠ n in atTop, ∀ i, 0 < v n i) (d : ℕ → ℝ) :
    Tendsto (fun x => exp (d x.1) * (pooledEvidence E (u x.1) (b x.1) Xs x.1 x.2 /
        pooledEvidence D (v x.1) (b x.1) Xs x.1 x.2)) (inProbability P) atTop ↔
      ∀ i, (D i).Covers E b (fun n j => d n + log (u n j) - log (v n i)) := by
  let F (x : ℕ × Ω) := energies D (b x.1) Xs x + priorCorrection (v x.1)
  let G (x : ℕ × Ω) := energies E (b x.1) Xs x + priorCorrection (u x.1)
  refine Iff.trans ?_ ((Pool.ratio_iff (P := P) F G d).trans ?_)
  · refine tendsto_congr' (eventually_of_ae ?_)
    filter_upwards [hu,hv] with n hn hm
    filter_upwards [ae_pooledEvidence E hn hiid (b n) n,ae_pooledEvidence D hm hiid (b n) n]
      with ω hl hr
    simp only [hl,hr,evidenceRatio_eq,F,G]
  have hh (B : Basin q) : B.TracksEnergy P Xs b (fun x => B.energy (b x.1) Xs x) := by
    simpa only [add_zero] using B.tracks_energy hiid hb ht
      (V := fun _ => 0) (Tight.of_tendsto_zero tendsto_const_nhds)
  refine forall_congr' fun i => ?_
  rw [← (D i).wins_iff E hiid (hd i) he (h₂ i) ht (hh (D i))
    (G := fun x => energies E (b x.1) Xs x) (fun j => hh (E j))]
  apply iff_of_eq
  congr 1
  funext x j
  simp only [F,G,energies,Pi.add_apply,priorCorrection]
  ring


open Rati.Learning Panel

/-- The gate for a fixed competition may be used at arbitrary
temperatures. For an injection into the denominator the result is
exactly a posterior event, without clipping. -/
def poolGate (v : I → ℝ) (u : J → ℝ) (hiid : IsIIDSample q Xs P) (b : ℕ → ℝ) :
    Gate P :=
  evidenceGate D E v u hiid (b := fun x => b x.1)
    (fun n => (show AEMeasurable (fun _ : Ω => b n) P from aemeasurable_const))

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Nonempty I] [Nonempty J] in
theorem poolGate_event {v : I → ℝ} (hv : ∀ i, 0 < v i) (hiid : IsIIDSample q Xs P)
    {ι : J → I} (hι : Function.Injective ι) (b : ℕ → ℝ) (x : ℕ × Ω) :
    (poolGate (D ∘ ι) D v (v ∘ ι) hiid b).prob x =
      ∑ j, share D (ι j) v Xs x.2 b x.1 := by
  classical
  let Z (i : I) := v i * evidence (D i).p (D i).W (D i).φ (b x.1) Xs x.1 x.2
  have hp (i) : 0 ≤ Z i := mul_nonneg (hv i).le (setIntegral_nonneg
    (D i).standing.compact.measurableSet fun w hw =>
      mul_nonneg (exp_pos _).le ((D i).prior.nonneg hw))
  have hd := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)
  have he : (∑ j, Z (ι j)) ≤ ∑ i, Z i := by
    rw [← Finset.sum_image (f := Z) hι.injOn]
    exact Finset.sum_le_univ_sum_of_nonneg hp
  have h₀ := div_nonneg (Finset.sum_nonneg (s := Finset.univ) (fun j _ => hp (ι j))) hd
  change max 0 (min 1 ((∑ j, Z (ι j)) / ∑ i, Z i)) = ∑ j, Z (ι j) / ∑ i, Z i
  rw [min_eq_right (div_le_one_of_le₀ he hd),max_eq_right h₀,Finset.sum_div]

variable {u : J → ℝ} {v : I → ℝ} {N : ℕ → ℕ} {Y : Type*} [Fintype Y]

/-- Necessary and sufficient panel size, including aggregate queries
that can succeed while *no* single numerator component is reliable. -/
theorem pool_detection (hiid : IsIIDSample q Xs P)
    (hd : ∀ i, Integrable (D i).reference q) (he : ∀ j, Integrable (E j).reference q)
    (h₂ : ∀ i j, MemLp ((E j).contrast (D i)) 2 q)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    (hu : ∀ j, 0 < u j) (hv : ∀ i, 0 < v i) (hN : Tendsto N atTop atTop)
    (ν p : ProbDist Y ℝ) :
    let G := poolGate E D v u hiid b
    Separates (G.report ν p) (G.report ν ν) N ↔
      p ≠ ν ∧ ∀ i, (D i).Covers E b (fun n _ => log (N n) / Gate.order ν p ν) := by
  let R (x : ℕ × Ω) := pooledEvidence E u (b x.1) Xs x.1 x.2 / pooledEvidence D v (b x.1) Xs x.1 x.2
  refine (Gate.background_iff ν p _ hN).trans (and_congr_right' ?_)
  exact (Gate.enough_clip (R := R) (fun _ => rfl) hN (Gate.order_pos ν p ν)).trans
    (pool_comparison E D hiid hd he h₂ hb ht hu hv (fun n => log (N n) / Gate.order ν p ν))

section AboveLog

variable {d : ℕ → ℝ}

omit [IsProbabilityMeasure q] [Fintype J] [Nonempty J] in
private theorem penalty_diff (ht : AboveLog b) (hl : ∀ j, (E j).loss = B.loss) (j : J) :
    Tendsto (fun n : ℕ => ((B.profile 1).realScore (n * b n) -
      ((E j).profile 1).realScore (n * b n)) / (b n * √n)) atTop (𝓝 0) := by
  have he := (ht.penalty B).sub (ht.penalty (E j))
  rw [sub_self] at he
  refine he.congr fun n => ?_
  rw [hl]
  ring

omit [IsProbabilityMeasure q] [Nonempty J] in
/-- At tied loss, above the logarithmic crossover, pooled reliability
has precisely two sources. Either some component always clears the
moving margin, or centered log likelihoods cancel in a convex mixture
of distinct alternatives. -/
theorem AboveLog.cover_iff (ht : AboveLog b) (hl : ∀ j, (E j).loss = B.loss)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n) :
    B.Covers E b (fun n _ => d n) ↔
      Pool.Cancels q (centered B E) ∨
      Pool.Clears (advantage B E b (fun n _ => d n)) (Pool.loading q (centered B E) b) := by
  apply Pool.covers_iff_cancel_or_clear
  intro j hj δ hδ
  have hp := (penalty_diff B E ht hl j).add_const δ
  rw [zero_add] at hp
  refine tendsto_atTop_mono' atTop ?_ (ht.noise.atTop_mul_pos hδ hp)
  filter_upwards [ht.noise.eventually_gt_atTop 0,hd] with n hn hd'
  have hb := pos_of_mul_pos_left hn (sqrt_nonneg _)
  simp only [advantage,Pool.loading,ite_eq_right hj,abs_of_pos hb,mul_add,
    mul_div_cancel₀ _ hn.ne']
  linarith

omit [IsProbabilityMeasure q] [Nonempty J] in
/-- If the query already includes the opponent, it covers that
opponent as soon as the log budget diverges. -/
theorem Covers.member {j : J} (he : E j = B) (b : ℕ → ℝ) (hd : Tendsto d atTop atTop) :
    B.Covers E b (fun n _ => d n) := by
  have hz : centered B E j =ᵐ[q] 0 := ae_of_all _ fun x => by
    simp [centered,he,contrast]
  intro z _ δ _ M
  filter_upwards [hd.eventually_ge_atTop M] with n hn
  refine ⟨j,?_⟩
  simpa [advantage,Pool.loading,hz,he] using hn


omit [IsProbabilityMeasure q] [Fintype J] [Nonempty J] in
private theorem penalty_bound [Finite J] (ht : AboveLog b) (hl : ∀ j, (E j).loss = B.loss)
    (d : ℕ → ℝ) :
    ∀ᶠ n in atTop, ∀ j, |advantage B E b (fun n _ => d n) n j - d n| ≤ b n * √n := by
  refine eventually_all.mpr fun j => ?_
  have hh := (penalty_diff B E ht hl j).abs
  rw [abs_zero] at hh
  filter_upwards [ht.noise.eventually_gt_atTop 0,hh.eventually_le_const one_pos] with n hn hy
  rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,one_mul] at hy
  unfold advantage
  rw [add_sub_assoc,add_sub_cancel_left]
  exact hy

omit [IsProbabilityMeasure q] in
/-- Explicit classification above the crossover at a common best loss.
Either references cancel, one matching reference wins by its two
singular penalties and the budget, or the budget dominates β√n.
The matching component in the second alternative is fixed for all n. -/
theorem AboveLog.cover_cases (ht : AboveLog b) (hl : ∀ j, (E j).loss = B.loss)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n) :
    B.Covers E b (fun n _ => d n) ↔
      Pool.Cancels q (centered B E) ∨
      (∃ j, (E j).reference =ᵐ[q] B.reference ∧
        Tendsto (fun n => advantage B E b (fun n _ => d n) n j) atTop atTop) ∨
      Tendsto (fun n : ℕ => d n / (b n * √n)) atTop atTop := by
  classical
  let K := {j | (E j).reference =ᵐ[q] B.reference}
  have he (j) : centered B E j =ᵐ[q] 0 ↔ j ∈ K := by
    simp only [EventuallyEq,centered,hl,sub_self,sub_zero,contrast,Pi.sub_apply,Pi.zero_apply,
      sub_eq_zero,K,mem_ofPred_eq]
  have hp : ∀ᶠ n in atTop, 0 < b n * √n ∧ 0 < b n := by
    filter_upwards [ht.noise.eventually_gt_atTop 0] with n hn
    exact ⟨hn,pos_of_mul_pos_left hn (sqrt_nonneg _)⟩
  rw [ht.cover_iff B E hl hd]
  apply or_congr_right
  constructor
  · intro hc
    by_cases hk : K.Nonempty
    · have : Nonempty K := hk.to_subtype
      obtain ⟨j,hj⟩ := exists_optimal (fun j : K => (E j).profile 1)
      have ho : ∀ᶠ n in atTop, ∀ k : K,
          ((E j).profile 1).realScore (n * b n) ≤ ((E k).profile 1).realScore (n * b n) := by
        refine eventually_all.mpr fun k => ?_
        rcases hj.eq_or_ahead k with hh|hh
        · exact Eventually.of_forall fun _ => le_of_eq (congrArg (fun p : Profile =>
            p.realScore _) hh)
        exact ((hh.realGap.comp ht.scale).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
      refine .inl ⟨j,j.property,tendsto_atTop.mpr fun M => ?_⟩
      filter_upwards [hc (max M 2),hp,ho,penalty_bound B E ht hl d] with n hn hpos hno hne
      obtain ⟨k,hk⟩ := hn
      by_cases h : k ∈ K
      · rw [Pool.loading,ite_eq_left ((he k).mpr h)] at hk
        unfold advantage at hk ⊢
        linarith [hno ⟨k,h⟩,le_max_left M 2]
      rw [Pool.loading,ite_eq_right (mt (he k).mp h),abs_of_pos hpos.2] at hk
      linarith [le_max_left M 2,mul_le_mul_of_nonneg_right (le_max_right M 2) hpos.1.le,
        (abs_le.mp (hne j)).1,(abs_le.mp (hne k)).2]
    right
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [hc (max M 0 + 1),hp,penalty_bound B E ht hl d] with n hn hpos hne
    obtain ⟨k,hk'⟩ := hn
    have h : ¬ centered B E k =ᵐ[q] 0 := fun h => hk ⟨k,(he k).mp h⟩
    rw [Pool.loading,ite_eq_right h,abs_of_pos hpos.2] at hk'
    rw [le_div_iff₀ hpos.1]
    linarith [le_max_right M 0,mul_le_mul_of_nonneg_right (le_max_left M 0) hpos.1.le,
      (abs_le.mp (hne k)).2]
  rintro (⟨j,hj,h⟩|h) M
  · filter_upwards [h.eventually_ge_atTop M] with n hn
    exact ⟨j,by simpa [Pool.loading,(he j).mpr hj] using hn⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  filter_upwards [ht.noise.eventually_ge_atTop 1,hp,h.eventually_ge_atTop (2 * |M| + 1),
    penalty_bound B E ht hl d] with n hn hpos hd' hne
  rw [le_div_iff₀ hpos.1] at hd'
  refine ⟨j,?_⟩
  have hy := mul_le_mul_of_nonneg_left hn (abs_nonneg M)
  have hu : Pool.loading q (centered B E) b n j ≤ b n * √n := by
    rw [Pool.loading,abs_of_pos hpos.2]
    split <;> first | exact hpos.1.le | exact le_rfl
  apply le_trans (mul_le_mul (le_abs_self M) (add_le_add_right hu 1)
    (add_nonneg zero_le_one (Pool.loading_nonneg _ _ _)) (abs_nonneg M))
  linarith [(abs_le.mp (hne j)).1]

end AboveLog
end Basin
end Rati.SLT.Phase
