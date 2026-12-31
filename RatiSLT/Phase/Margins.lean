/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Pathwise
import RatiSLT.Phase.Temperature
import RatiSLT.Phase.Fluctuations

/-!
# Exact margins against competing singular basins

How much log budget is enough for selection or repeated observation
of a competing component? A reference contrast with nonzero variance
has a nondegenerate Gaussian limit, so no fixed multiple of its
fluctuation scale suffices for reliable recovery. Constant contrasts,
including nonzero constants in misspecified problems, pay no such cost.

The same calculation works for all deterministic bounded temperature
sequences once the local remainders have been controlled. Here we
isolate its probabilistic and algebraic parts.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Set Real SingularLearningTheory
open scoped NNReal ProbabilityTheory

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {q : Measure X} {Xs : ℕ → Ω → X}

theorem horizon_top_iff (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ → ℝ) :
    Tendsto (fun x => d x.1) (inProbability P) atTop ↔ Tendsto d atTop atTop := by
  refine ⟨fun h => tendsto_atTop.mpr fun M => ?_, fun h => h.comp horizon⟩
  filter_upwards [eventually_inProbability.mp (h.eventually_ge_atTop M)
    (1/2) (by norm_num)] with n hn
  by_contra h'
  simp [h'] at hn
  norm_num at hn

theorem Tight.bounded {U : ℕ × Ω → ℝ} {K : ℝ} (h : ∀ᶠ x in inProbability P, |U x| ≤ K) :
    Tight P U := by
  intro ε hε
  exact ⟨K, by simpa only [not_le] using eventually_inProbability.mp h ε hε⟩

theorem Tight.dominate {U V : ℕ × Ω → ℝ} (h : Tight P V)
    (he : ∀ᶠ x in inProbability P, |U x| ≤ V x) : Tight P U := by
  intro ε hε
  obtain ⟨M,hM⟩ := h _ (half_pos hε)
  refine ⟨M,?_⟩
  filter_upwards [hM,eventually_inProbability.mp he _ (half_pos hε)] with n hn hb
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hb).trans_eq (add_halves ε)))
  intro ω hω
  exact or_iff_not_imp_right.mpr fun h' => lt_of_lt_of_le hω
    ((not_not.mp h').trans (le_abs_self _))

theorem Tight.mul {U V : ℕ × Ω → ℝ} (h : Tight P U) (h' : Tight P V) :
    Tight P (fun x => U x * V x) := by
  intro ε hε
  obtain ⟨M,hM⟩ := h _ (half_pos hε)
  obtain ⟨N,hN⟩ := h' _ (half_pos hε)
  refine ⟨M * N,?_⟩
  filter_upwards [hM,hN] with n hn hb
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hb).trans_eq (add_halves ε)))
  intro ω hω
  by_contra h'
  simp only [mem_union,mem_ofPred_eq,not_or,not_lt] at h'
  change M * N < |U (n, ω) * V (n, ω)| at hω
  rw [abs_mul] at hω
  exact hω.not_ge (mul_le_mul h'.1 h'.2 (abs_nonneg _) ((abs_nonneg _).trans h'.1))

theorem Tight.perturb {R : ℕ × Ω → ℝ} (hr : Tight P R) (U : ℕ × Ω → ℝ) :
    Tendsto (fun x => U x + R x) (inProbability P) atTop ↔
      Tendsto U (inProbability P) atTop :=
  ⟨fun h => by simpa only [add_neg_cancel_right] using hr.neg.add_atTop h,hr.add_atTop⟩

/-- No continuity or monotonicity of either deterministic sequence
is required, including when σ oscillates between zero and infinity. -/
theorem margin_iff {U : ℕ × Ω → ℝ} {σ : ℕ → ℝ} (hu : Tight P U)
    (hl : ∀ M, ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, δ ≤ P.real {ω | M < U (n, ω)})
    (hs : ∀ᶠ n in atTop, 0 ≤ σ n) (d : ℕ → ℝ) :
    Tendsto (fun x => d x.1 - σ x.1 * U x) (inProbability P) atTop ↔
      Tendsto (fun n => d n / (1 + σ n)) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.mpr fun M => ?_
    obtain ⟨δ,hδ,he⟩ := hl M
    filter_upwards [he,hs,eventually_inProbability.mp (h.eventually_ge_atTop M)
      _ (half_pos hδ)] with n hn hp hb
    rw [le_div_iff₀ (by positivity)]
    by_contra! hlt
    apply (half_lt_self hδ).not_ge
    refine (hn.trans (measureReal_mono ?_)).trans hb
    intro ω hw
    change M < U (n, ω) at hw
    change ¬ M ≤ d n - σ n * U (n, ω)
    nlinarith [mul_le_mul_of_nonneg_left hw.le hp]
  intro h
  refine tendsto_atTop.mpr fun M => eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨K,hK⟩ := hu ε hε
  filter_upwards [hK,hs,h.eventually_ge_atTop (max M K)] with n hn hp hd
  rw [le_div_iff₀ (by positivity)] at hd
  refine (measureReal_mono ?_).trans hn
  intro ω hw
  change K < |U (n, ω)|
  refine lt_of_not_ge fun hle => hw ?_
  have he := mul_le_mul_of_nonneg_left
    ((le_abs_self (U (n, ω))).trans (hle.trans (le_max_right M K))) hp
  change M ≤ d n - σ n * U (n, ω)
  linarith [le_max_left M K]

/-- The upper-tail hypothesis in `margin_iff` is automatic for a
nondegenerate Gaussian limit. -/
theorem gaussian_margin_iff {Y : ℕ → Ω → ℝ} {σ : ℕ → ℝ} {v : ℝ≥0}
    (h : TendstoInDistribution Y atTop id (fun _ => P) (gaussianReal 0 v))
    (hv : v ≠ 0) (hs : ∀ᶠ n in atTop, 0 ≤ σ n) (d : ℕ → ℝ) :
    Tendsto (fun x => d x.1 - σ x.1 * Y x.1 x.2) (inProbability P) atTop ↔
      Tendsto (fun n => d n / (1 + σ n)) atTop atTop := by
  refine margin_iff (U := fun x => Y x.1 x.2) ?_ ?_ hs d
  · intro ε hε
    let E (m : ℕ) := {x : ℝ | m ≤ |x|}
    have hc (m : ℕ) : IsClosed (E m) := isClosed_le continuous_const continuous_abs
    have hr := tendsto_measure_iInter_atTop (μ := (gaussianReal 0 v).map id)
      (fun m => (hc m).measurableSet.nullMeasurableSet)
      (fun i j hij x hx => show (i : ℝ) ≤ |x| from (Nat.cast_le.mpr hij).trans hx)
      ⟨0,measure_ne_top _ _⟩
    have hz : (⋂ m, E m) = ∅ := by
      ext x
      simp [E,exists_nat_gt]
    rw [hz,measure_empty] at hr
    obtain ⟨M,hM⟩ := (hr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hc M)
    refine ⟨M,?_⟩
    filter_upwards [eventually_lt_of_limsup_lt (hu.trans_lt hM)] with n hn
    change P.map (Y n) (E M) < ENNReal.ofReal ε at hn
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (hc M).measurableSet] at hn
    exact ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono fun ω hx =>
      (show (M : ℝ) < |Y n ω| from hx).le).trans hn.le)
  intro M
  have hz : ((gaussianReal 0 v).map id) (frontier (Ioi M)) = 0 := by
    rw [Measure.map_id, frontier_Ioi]
    exact gaussianReal_absolutelyContinuous _ hv (measure_singleton _)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Ioi M) hz
  change Tendsto (fun n => (P.map (Y n)) (Ioi M)) atTop
    (𝓝 (((gaussianReal 0 v).map id) (Ioi M))) at ht
  rw [Measure.map_id] at ht
  have hp : 0 < (gaussianReal 0 v).real (Ioi M) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro he
    exact (isOpen_Ioi.measure_pos volume nonempty_Ioi).ne'
      (gaussianReal_absolutelyContinuous' _ hv he)
  refine ⟨_,half_pos hp,?_⟩
  have he := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  filter_upwards [he.eventually_const_le (half_lt_self hp)] with n hn
  simp only [Function.comp_apply,Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable n) measurableSet_Ioi] at hn
  exact hn

section Multiplication

variable {α : Type*} {l : Filter α} [Fintype I] [Nonempty I]

/-- A diverging amplified posterior probability is equivalent to
a diverging log advantage against every competitor, including itself. -/
theorem amplified_iff (F : α → I → ℝ) (r : α → ℝ) (i : I) :
    Tendsto (fun x => exp (r x) * posterior (F x) i) l atTop ↔
      ∀ j, Tendsto (fun x => r x + F x j - F x i) l atTop := by
  constructor
  · intro ht j
    have hu : Tendsto (fun x => exp (r x + F x j - F x i)) l atTop := by
      refine tendsto_atTop_mono (fun x => ?_) ht
      rw [add_sub_assoc, exp_add]
      exact mul_le_mul_of_nonneg_left (posterior_le_odds _ _ _) (exp_pos _).le
    simpa only [Function.comp_def,log_exp] using tendsto_log_atTop.comp hu
  intro h
  let e (x : α) (j : I) := exp (-(r x + F x j - F x i))
  have ht (j) : Tendsto (fun x => e x j) l (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h j))
  have hh := tendsto_finsetSum Finset.univ fun j _ => ht j
  rw [Finset.sum_const_zero] at hh
  have hp (x : α) : 0 < ∑ j, e x j := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  refine (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall hp⟩)).congr fun x => ?_
  have he (j) : e x j = (exp (r x))⁻¹ * exp (F x i - F x j) := by
    unfold e
    rw [← exp_neg,← exp_add]
    ring_nf
  simp only [Function.comp_apply,he,← Finset.mul_sum,mul_inv,inv_inv,posterior_eq_inv_sum]

theorem budget_pow_iff (U : α → ℝ) (hu : ∀ x, 0 ≤ U x) (N : α → ℕ)
    (hN : ∀ᶠ x in l, 0 < N x) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun x => N x * (U x) ^ k) l atTop ↔
      Tendsto (fun x => exp (log (N x) / k) * U x) l atTop := by
  let W x := exp (log (N x) / k) * U x
  have he : ∀ᶠ x in l, N x * (U x) ^ k = W x ^ k := by
    filter_upwards [hN] with x hx
    unfold W
    rw [mul_pow,← exp_nat_mul,mul_div_cancel₀ _ (by positivity),exp_log (by positivity)]
  rw [tendsto_congr' he]
  refine ⟨fun h => tendsto_atTop.mpr fun c => ?_,fun h => (tendsto_pow_atTop hk.ne').comp h⟩
  filter_upwards [h.eventually_ge_atTop (c ^ k)] with x hx
  by_contra! hu'
  have hw : 0 ≤ W x := mul_nonneg (exp_pos _).le (hu x)
  exact hx.not_gt (pow_lt_pow_left₀ hu' hw hk.ne')

theorem amplified_pow_iff (F : α → I → ℝ) (N : α → ℕ)
    (hN : ∀ᶠ x in l, 0 < N x) {k : ℕ} (hk : 0 < k) (i : I) :
    Tendsto (fun x => N x * (posterior (F x) i) ^ k) l atTop ↔
      ∀ j, Tendsto (fun x => log (N x) / k + F x j - F x i) l atTop :=
  (budget_pow_iff (fun x => posterior (F x) i) (fun _ => (posterior_pos _ _).le)
    N hN hk).trans (amplified_iff _ _ _)

end Multiplication

namespace Basin

variable (B C : Basin q) {b : ℕ → ℝ}

/-- Scale of fluctuations up to fixed factors. A constant reference
contrast can be nonzero, especially under misspecification. -/
def uncertainty (β : ℝ) (n : ℕ) : ℝ :=
  if Var[B.contrast C; q] = 0 then 1 else 1 + β * √n

/-- The population advantage of C over B, augmented by a deterministic
budget d and measured in units of reference noise. -/
def margin (b d : ℕ → ℝ) (n : ℕ) : ℝ :=
  (d n + (B.profile 1).realScore (n * b n) - (C.profile 1).realScore (n * b n)) /
    B.uncertainty C (b n) n

theorem log_scale {t : ℝ} (ht : 1 < t) :
    log (laplaceScale B.lam B.m t) = B.loss * t - (B.profile 1).realScore t := by
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  rw [laplaceScale, log_mul (by positivity) (by positivity), log_rpow hp, log_rpow hl]
  unfold profile Profile.basin Profile.realScore
  dsimp
  ring

/-- Exact selection test for the empirical leading terms. At arbitrary
sample sizes the effective scale nβ controls both singular penalties.
Only the *difference* of reference log likelihoods needs finite variance. -/
theorem approximation_iff [IsProbabilityMeasure q]
    (hiid : IsIIDSample q Xs P) (hB : Integrable B.reference q)
    (hC : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q)
    (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop) (d : ℕ → ℝ) :
    Tendsto (fun x => d x.1 + B.approximation (b x.1) (x.1 * b x.1) Xs x -
        C.approximation (b x.1) (x.1 * b x.1) Xs x) (inProbability P) atTop ↔
      Tendsto (B.margin C b d) atTop atTop := by
  let U (n : ℕ) (ω : Ω) := (√n)⁻¹ * (∑ k ∈ Finset.range n, B.contrast C (Xs k ω) -
    n * (C.loss - B.loss))
  let D (n : ℕ) :=
    d n + (B.profile 1).realScore (n * b n) - (C.profile 1).realScore (n * b n)
  have he : (fun x => d x.1 + B.approximation (b x.1) (x.1 * b x.1) Xs x -
        C.approximation (b x.1) (x.1 * b x.1) Xs x) =ᶠ[inProbability P]
      fun x => D x.1 - b x.1 * √x.1 * U x.1 x.2 := by
    filter_upwards [horizon.eventually (eventually_gt_atTop 0),
      (ht.comp horizon).eventually (eventually_gt_atTop 1)] with ⟨n,ω⟩ hn hu
    change 1 < n * b n at hu
    change 0 < n at hn
    simp only [approximation, B.log_scale hu, C.log_scale hu, D, U, contrast_sum]
    rw [mul_assoc (b n) (√n),mul_inv_cancel_left₀ (by positivity)]
    ring
  rw [tendsto_congr' he]
  unfold margin
  by_cases hv : Var[B.contrast C; q] = 0
  · have hz := ae_eq_integral_of_variance_eq_zero h₂ hv
    rw [B.contrast_mean C hB hC] at hz
    have ha : ∀ᵐ ω ∂P, ∀ k, B.contrast C (Xs k ω) = C.loss - B.loss :=
      ae_all_iff.mpr fun k => (hiid.measurePreserving k).quasiMeasurePreserving.ae hz
    have hu : (fun x => D x.1 - b x.1 * √x.1 * U x.1 x.2) =ᶠ[inProbability P]
        fun x => D x.1 := by
      refine eventually_of_ae (Eventually.of_forall fun n => ?_)
      filter_upwards [ha] with ω hω
      simp [U,hω,mul_sub]
    rw [tendsto_congr' hu,horizon_top_iff]
    simp only [uncertainty,hv,ite_true,div_one,D]
  have hc := centered_clt (f := B.contrast C)
    (B.measurable_reference.sub C.measurable_reference) h₂ hiid
  rw [B.contrast_mean C hB hC] at hc
  have hpos : 0 < Var[B.contrast C; q] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv)
  have hp : ∀ᶠ n in atTop, 0 ≤ b n * √n := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have := pos_of_mul_pos_right hn (Nat.cast_nonneg _)
    positivity
  simpa only [uncertainty,hv,ite_false,D,U] using
    gaussian_margin_iff hc (Real.toNNReal_pos.mpr hpos).ne' hp D

/-- Empirical costs with any tight additive correction, including
fixed prior weights or a tight random adjustment. -/
def TracksEnergy (P : Measure Ω) (Xs : ℕ → Ω → X) (b : ℕ → ℝ)
    (F : ℕ × Ω → ℝ) : Prop :=
  Tight P (fun x => F x - B.approximation (b x.1) (x.1 * b x.1) Xs x)

theorem gap_iff [IsProbabilityMeasure q]
    (hiid : IsIIDSample q Xs P) (hB : Integrable B.reference q)
    (hC : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q)
    (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    {F G : ℕ × Ω → ℝ} (hf : B.TracksEnergy P Xs b F) (hg : C.TracksEnergy P Xs b G)
    (d : ℕ → ℝ) :
    Tendsto (fun x => d x.1 + F x - G x) (inProbability P) atTop ↔
      Tendsto (B.margin C b d) atTop atTop := by
  rw [← B.approximation_iff C hiid hB hC h₂ ht, iff_comm,
    ← (Tight.sub hf hg).perturb]
  exact tendsto_congr' (Eventually.of_forall fun x => by ring)

variable [IsProbabilityMeasure q] [Fintype I] [Nonempty I]
  (D : I → Basin q) {F : ℕ × Ω → I → ℝ}

/-- Deterministic dates may have arbitrary log prior offsets. The random
costs are allowed further tight adjustments on the sample space. -/
theorem select_iff (hiid : IsIIDSample q Xs P) (i : I)
    (h : ∀ j, Integrable (D j).reference q) (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    (v : ℕ → I → ℝ) (hf : ∀ j, (D j).TracksEnergy P Xs b (fun x => F x j)) :
    Tendsto (fun x => posterior (F x + v x.1) i) (inProbability P) (𝓝 1) ↔
      ∀ j, j ≠ i → Tendsto ((D j).margin (D i) b (fun n => v n j - v n i)) atTop atTop := by
  rw [posterior_tendsto_one_iff]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [← (D j).gap_iff (D i) hiid (h j) (h i) (h₂ j) ht (hf j) (hf i)]
  exact tendsto_congr' (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)

/-- Exact width criterion for empirical posterior mass raised to
a positive power. Includes the necessary test on the budget itself. -/
theorem amplify_iff (hiid : IsIIDSample q Xs P) (i : I)
    (h : ∀ j, Integrable (D j).reference q) (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    (hf : ∀ j, (D j).TracksEnergy P Xs b (fun x => F x j))
    {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, 0 < N n) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun x => N x.1 * (posterior (F x) i) ^ k) (inProbability P) atTop ↔
      ∀ j, Tendsto ((D j).margin (D i) b (fun n => log (N n) / k)) atTop atTop := by
  rw [amplified_pow_iff F (fun x => N x.1) (horizon.eventually hN) hk]
  refine forall_congr' fun j => ?_
  exact (D j).gap_iff (D i) hiid (h j) (h i) (h₂ j) ht (hf j) (hf i)
    (fun n => log (N n) / k)

end Basin
end Rati.SLT.Phase
