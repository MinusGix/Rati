/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Turnover
import RatiSLT.Analytic.Recrossing
import RatiSLT.Phase.Recurrence
import RatiSLT.Phase.Contact

/-!
# Half-normal law for revision along an optimal segment

Assume all population-optimal reference log densities lie between
two of them, modulo null sets. Higher-loss alternatives are unrestricted.
The cumulative KL between consecutive posteriors divided by β√n
tends in law to half the standard deviation of the endpoint contrast
times an absolute standard normal.

On the original history this comes from a discrete local time. The
difference between the local time and the absolute final contrast
is a predictable sign transform with an ordinary normal limit.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential Reflection Learning
open scoped ProbabilityTheory

variable {I X Ω : Type*} [Fintype I] [mx : MeasurableSpace X]
  [m : MeasurableSpace Ω] {q : Measure X} [IsProbabilityMeasure q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {β : ℝ}
  {D : I → Basin q} {a d : I}

/-- The optimal reference log densities lie in the line segment
between the references at a and d, with distinct endpoints. -/
structure Segment (D : I → Basin q) (a d : I) : Prop where
  right : d ∈ tied D a
  distinct : ¬ (D d).reference =ᵐ[q] (D a).reference
  between : ∀ i ∈ tied D a, ∃ u ∈ Icc (0:ℝ) 1, (D i).contrast (D a) =ᵐ[q]
    fun x => u * (D d).contrast (D a) x

omit [IsProbabilityMeasure q] in
/-- A two-way tie, even in the presence of further inferior basins. -/
theorem segment_of_pair (hd : d ∈ tied D a) (ht : ∀ j ∈ tied D a, j = a ∨ j = d)
    (hne : ¬ (D d).reference =ᵐ[q] (D a).reference) : Segment D a d := by
  refine ⟨hd,hne,fun j hj => ?_⟩
  rcases ht j hj with rfl|rfl
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,.of_forall fun _ => by simp [contrast]⟩
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,.of_forall fun _ => by simp⟩

omit [IsProbabilityMeasure q] in
/-- Selecting the extreme slopes recovers the segment from an
affine representation. -/
theorem segment_of_line {c : I → ℝ} {f : X → ℝ} (h : OnLine D c f)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hd : d ∈ tied D a)
    (hc : ∀ i ∈ tied D a, c i ∈ Icc (c a) (c d)) (hgap : c a < c d) :
    Segment D a d ∧ (D d).width (D a) = (c d - c a) * √Var[f; q] := by
  have hp := sub_pos.mpr hgap
  have he := h.parallel a d ha ((mem_tied D a d).mp hd)
  have hv : Var[(D d).contrast (D a); q] = (c d - c a)^2 * Var[f; q] :=
    (variance_congr he).trans (variance_const_mul _ _ _)
  refine ⟨⟨hd,?_,?_⟩,?_⟩
  · intro hn
    have hh : (D d).contrast (D a) =ᵐ[q] fun _ => 0 :=
      hn.mono fun _ he => sub_eq_zero.mpr he
    have h₀ := variance_congr hh
    rw [hv,variance_eq_integral aemeasurable_const] at h₀
    simp only [integral_zero,sub_self,zero_pow (by decide : 2 ≠ 0)] at h₀
    exact (mul_pos (sq_pos_of_pos hp) h.variance).ne h₀.symm
  · intro i hi
    refine ⟨(c i-c a)/(c d-c a),⟨div_nonneg (sub_nonneg.mpr (hc i hi).1) hp.le,
      (div_le_one hp).mpr (by linarith [(hc i hi).2])⟩,?_⟩
    filter_upwards [he,h.parallel a i ha ((mem_tied D a i).mp hi)] with x hx hy
    rw [hx,hy,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  · rw [width,hv,sqrt_mul (sq_nonneg _),sqrt_sq hp.le]

def axis (D : I → Basin q) (a d : I) (x : X) :=
  (D d).contrast (D a) x / (D d).width (D a)

theorem Segment.positive (h : Segment D a d) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    0 < (D d).width (D a) :=
  sqrt_pos.mpr ((D d).contrast_variance (D a) (hi d) (hi a)
    (h₂ d) ((mem_tied D a d).mp h.right) h.distinct)

theorem Segment.standard (h : Segment D a d) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    Standard q (axis D a d) := by
  have hz := (D d).contrast_mean (D a) (hi d) (hi a)
  rw [(mem_tied D a d).mp h.right,sub_self] at hz
  refine ⟨((D d).measurable_reference.sub (D a).measurable_reference).div_const _,?_,?_⟩
  · simp only [axis,integral_div,hz,zero_div]
  · have hw : (D d).width (D a) ^ 2 = ∫ x, (D d).contrast (D a) x ^ 2 ∂q := by
      rw [width,sq_sqrt (variance_nonneg _ _), variance_eq_integral (h₂ d).aemeasurable,hz]
      simp
    simp only [axis,div_pow,integral_div,← hw]
    exact div_self (sq_pos_of_pos (h.positive hi h₂)).ne'

open scoped Classical in
/-- Trade only the endpoints. Choose a at zero contrast. -/
def endpointRule (D : I → Basin q) (a d : I) (Xs : ℕ → Ω → X)
    (n : ℕ) (ω : Ω) : ProbDist I ℝ :=
  if 0 < total (axis D a d) Xs n ω then ProbDist.dirac d else ProbDist.dirac a

omit [Fintype I] [IsProbabilityMeasure q] [IsProbabilityMeasure P] m in
theorem axis_sum (D : I → Basin q) (a d : I) (Xs : ℕ → Ω → X)
    (hw : 0 < (D d).width (D a)) (n : ℕ) (ω : Ω) :
    fitLog D Xs n ω d - fitLog D Xs n ω a =
      (D d).width (D a) * total (axis D a d) Xs n ω := by
  rw [← contrast_fitLog,total]
  simp only [axis,← Finset.sum_div,mul_div_cancel₀ _ hw.ne']

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem Segment.endpoints (h : Segment D a d) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ n, bestLog D a Xs n ω =
      max (fitLog D Xs n ω a) (fitLog D Xs n ω d) := by
  have hu (i) : ∀ᵐ ω ∂P, ∀ n, i ∈ tied D a →
      fitLog D Xs n ω i ≤ max (fitLog D Xs n ω a) (fitLog D Xs n ω d) := by
    by_cases hi : i ∈ tied D a
    swap
    · exact .of_forall fun _ _ hi' => False.elim (hi hi')
    obtain ⟨u,⟨h₀,h₁⟩,he⟩ := h.between i hi
    filter_upwards [ae_all_iff.mpr fun k =>
      (hiid.measurePreserving k).quasiMeasurePreserving.ae he] with ω hh n _
    have hf := Finset.sum_congr (s₁ := Finset.range n) rfl (fun k _ => hh k)
    rw [contrast_fitLog,← Finset.mul_sum, contrast_fitLog] at hf
    rcases le_total (fitLog D Xs n ω a) (fitLog D Xs n ω d) with hl|hl
    · rw [max_eq_right hl]
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr hl) h₁]
    · rw [max_eq_left hl]
      linarith [mul_nonpos_of_nonneg_of_nonpos h₀ (sub_nonpos.mpr hl)]
  filter_upwards [ae_all_iff.mpr hu] with ω hω n
  exact le_antisymm (Finset.sup'_le _ _ fun i hi => hω i n hi)
    (max_le (Finset.le_sup' _ (tied_self D a)) (Finset.le_sup' _ h.right))

omit [IsProbabilityMeasure P] in
theorem Segment.follows (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    Follows D a hiid (endpointRule D a d Xs) := by
  classical
  refine ⟨fun i => ⟨fun k => ?_,fun _ _ => ⟨(endpointRule ..).nonneg i,
    (endpointRule ..).le_one i⟩⟩,?_⟩
  · have hm := total_past hiid (h.standard hi h₂).meas k
    let : MeasurableSpace Ω := past hiid k
    have hh : (fun ω => endpointRule D a d Xs k ω i) =
        fun ω => if 0 < total (axis D a d) Xs k ω then
          (ProbDist.dirac (R := ℝ) d) i else (ProbDist.dirac a) i :=
      funext fun ω => by unfold endpointRule; split <;> rfl
    rw [hh]
    exact (Measurable.ite (measurableSet_lt measurable_const hm)
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards [h.endpoints hiid] with ω he n j hj
    rw [he]
    have hp := h.positive hi h₂
    have hs := axis_sum D a d Xs hp n ω
    unfold endpointRule at hj
    split at hj
    next hv =>
      have hj' : j = d := by by_contra hn; simp [hn] at hj
      subst j
      exact ⟨h.right,(max_eq_right (by linarith [mul_pos hp hv])).symm⟩
    next hv =>
      have hj' : j = a := by by_contra hn; simp [hn] at hj
      subst j
      exact ⟨tied_self D a,(max_eq_left (by
        linarith [mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp hv)])).symm⟩

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] m in
private theorem endpoint_pay (D : I → Basin q) (a d : I) (Xs : ℕ → Ω → X)
    (hw : 0 < (D d).width (D a)) (n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range n, ∑ j, endpointRule D a d Xs k ω j * (D j).reference (Xs k ω)) =
      fitLog D Xs n ω a + (D d).width (D a) / 2 *
        (total (axis D a d) Xs n ω - walk (axis D a d) Xs (hedge (axis D a d) Xs) n ω) := by
  classical
  unfold fitLog total walk
  rw [← Finset.sum_sub_distrib, Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold endpointRule hedge
  split
  · simp [ProbDist.dirac_apply,ite_mul,axis,contrast]
    field_simp
    ring
  · simp [ProbDist.dirac_apply,ite_mul]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
/-- An identity at *all* sample sizes. Both tied and repeated
observations are allowed. -/
theorem Segment.regret (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hw : 0 < (D d).width (D a)) :
    ∀ᵐ ω ∂P, ∀ n, switchingCost D a Xs (endpointRule D a d Xs) n ω =
      (D d).width (D a) / 2 * localTime (axis D a d) Xs n ω := by
  filter_upwards [h.endpoints hiid] with ω he n
  rw [switchingCost,he,endpoint_pay D a d Xs hw,localTime]
  have hs := axis_sum D a d Xs hw n ω
  rcases le_total (total (axis D a d) Xs n ω) 0 with hn|hn
  · rw [abs_of_nonpos hn, max_eq_left (by
      linarith [mul_nonpos_of_nonneg_of_nonpos hw.le hn])]
    ring
  · rw [abs_of_nonneg hn,max_eq_right (by linarith [mul_nonneg hw.le hn])]
    linarith

variable [Nonempty I]

def clockValue (D : I → Basin q) (a d : I) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  (D d).width (D a) / 2 * ((√n)⁻¹ * localTime (axis D a d) Xs n ω)

/-- Coupling to discrete local time in mean absolute error. -/
theorem Segment.local_tracking (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    Tendsto (fun n => ∫ ω, |turnover D β Xs n ω - clockValue D a d Xs n ω| ∂P)
      atTop (𝓝 0) := by
  refine ((h.follows hiid hi h₂).mean_tracking ha hi h₂ hβ).congr fun n => integral_congr_ae ?_
  filter_upwards [h.regret hiid (h.positive hi h₂)] with ω he
  rw [regretScale,he,clockValue]
  ring_nf

theorem Segment.local_approximation (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    TendstoInMeasure P (turnover D β Xs - clockValue D a d Xs) atTop 0 := by
  refine (h.follows hiid hi h₂).approximation ha hi h₂ hβ |>.congr (fun n => ?_)
    EventuallyEq.rfl
  filter_upwards [h.regret hiid (h.positive hi h₂)] with ω he
  simp only [Pi.sub_apply,regretScale,he,clockValue]
  ring

/-- **Half-normal posterior turnover.** The scale depends on the
endpoint contrast only. This includes finite competition with
arbitrarily many interior, repeated and strictly inferior alternatives. -/
theorem Segment.half_normal (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    TendstoInDistribution (turnover D β Xs) atTop
      (fun z : ℝ => (D d).width (D a) / 2 * |z|) (fun _ => P) (gaussianReal 0 1) := by
  have ht := (localTime_limit hiid (h.standard hi h₂)).continuous_comp
    (show Continuous (fun z : ℝ => (D d).width (D a) / 2 * z) by fun_prop)
  exact tendstoInDistribution_of_tendstoInMeasure_sub (X := clockValue D a d Xs) _ _ ht
    (h.local_approximation hiid hi ha h₂ hβ)
    (fun n => (turnover_integrable D hiid hi β n).aemeasurable)

/-- Surprisal of a label in the final posterior in units of β√n. -/
def surprise (D : I → Basin q) (i : I) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  -log (law D β Xs n ω i) / (β * √n)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem surprise_meas (D : I → Basin q) (i : I) (hiid : IsIIDSample q Xs P)
    (β : ℝ) (n : ℕ) : AEMeasurable (surprise D i β Xs n) P :=
  (((law_stake D hiid β i).meas n).aemeasurable.log.neg.div_const _)

omit [IsProbabilityMeasure P] in
/-- The leading surprisal is the empirical reference deficit.
The comparison also applies to labels with larger population loss. -/
theorem surprise_gap (D : I → Basin q) (a i : I) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => surprise D i β Xs n ω -
      (bestLog D a Xs n ω - fitLog D Xs n ω i) / √n) atTop (𝓝 0) := by
  filter_upwards [endpoint D a hiid ha hi hβ, (D i).relative_rate hiid hβ,
    (D i).ae_valid hiid] with ω he hr hv
  have hu := (((hr.mul log_div_sqrt).sub he).div_const β)
  rw [mul_zero,sub_zero,zero_div] at hu
  refine hu.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  rw [div_mul_div_cancel₀ hn.ne',surprise,law,log_posterior,energies,(hv n).energy]
  unfold pooled fitLog
  field_simp
  ring

/-- Subtract the average endpoint surprisal from the cumulative
revision cost. Both terms are observable in posterior weights. -/
def centeredTurnover (D : I → Basin q) (a d : I) (β : ℝ) (Xs : ℕ → Ω → X)
    (n : ℕ) (ω : Ω) :=
  turnover D β Xs n ω - (surprise D a β Xs n ω + surprise D d β Xs n ω) / 2

omit [IsProbabilityMeasure P] in
theorem Segment.endpoint_surprise (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hw : 0 < (D d).width (D a)) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (surprise D a β Xs n ω + surprise D d β Xs n ω) / 2 -
      (D d).width (D a) / 2 * ((√n)⁻¹ * |total (axis D a d) Xs n ω|)) atTop (𝓝 0) := by
  filter_upwards [h.endpoints hiid,surprise_gap D a a hiid hi ha hβ,
    surprise_gap D a d hiid hi ha hβ] with ω he h₁ h₂
  have ht := (h₁.add h₂).div_const 2
  rw [add_zero,zero_div] at ht
  refine ht.congr fun n => ?_
  have hs := congrArg abs (axis_sum D a d Xs hw n ω)
  rw [abs_mul, abs_of_pos hw] at hs
  rw [he]
  have hm : 2 * max (fitLog D Xs n ω a) (fitLog D Xs n ω d) -
      fitLog D Xs n ω a - fitLog D Xs n ω d =
      (D d).width (D a) * |total (axis D a d) Xs n ω| := by
    rw [← hs,abs_eq_max_neg]
    grind
  rw [div_eq_mul_inv,div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination -((√n)⁻¹ * (2:ℝ)⁻¹) * hm

section JointLaw

local notation "G" => axis D a d
local notation "σ" => (width (D d) (D a) / 2)
local notation "A" => hedge G Xs

private theorem Segment.transformed (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    Tendsto (fun x => centeredTurnover D a d β Xs x.1 x.2 -
      σ * ((√x.1)⁻¹ * walk G Xs A x.1 x.2)) (inProbability P) (𝓝 0) := by
  have hg := h.standard hi h₂
  have hm (n) : Measurable (total G Xs n) :=
    (total_past hiid hg.meas n).mono ((past hiid).le _) le_rfl
  have ht : Tendsto (fun x => (surprise D a β Xs x.1 x.2 + surprise D d β Xs x.1 x.2) / 2 -
      σ * ((√x.1)⁻¹ * |total G Xs x.1 x.2|)) (inProbability P) (𝓝 0) := by
    refine tendsto_inProbability_iff.mpr (tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (h.endpoint_surprise hiid hi ha (h.positive hi h₂) hβ))
    have he : AEMeasurable (fun ω => σ * ((√n)⁻¹ * |total G Xs n ω|)) P :=
      (measurable_const.mul (measurable_const.mul (hm n).abs)).aemeasurable
    have hl := ((surprise_meas D a hiid β n).add (surprise_meas D d hiid β n)).div_const 2
    exact (hl.sub he).aestronglyMeasurable
  have hu : Tendsto (fun x => turnover D β Xs x.1 x.2 - clockValue D a d Xs x.1 x.2)
      (inProbability P) (𝓝 0) :=
    tendsto_inProbability_iff.mpr (h.local_approximation hiid hi ha h₂ hβ)
  have hh := hu.sub ht
  rw [sub_zero] at hh
  refine hh.congr fun x => ?_
  unfold centeredTurnover clockValue localTime
  ring

/-- Posterior movement minus final endpoint surprise is
asymptotically centered Gaussian. -/
theorem Segment.centered_normal (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    TendstoInDistribution (centeredTurnover D a d β Xs) atTop
      (fun z : ℝ => σ * z) (fun _ => P) (gaussianReal 0 1) := by
  have hg := h.standard hi h₂
  have ht := (signed_clt hg (fun _ => hedge_signs hiid hg.meas)).continuous_comp
    (show Continuous (fun z : ℝ => σ * z) by fun_prop)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    (tendsto_inProbability_iff.mp (h.transformed hiid hi ha h₂ hβ)) (fun n => ?_)
  exact (turnover_integrable D hiid hi β n).aemeasurable.sub
    (((surprise_meas D a hiid β n).add (surprise_meas D d hiid β n)).div_const 2)

omit [Nonempty I] in
private theorem match_tail {Y V : ℕ → Ω → ℝ} {Z : ℝ → ℝ}
    (h : TendstoInDistribution Y atTop Z (fun _ => P) (gaussianReal 0 1))
    {r c : ℝ} (hc : 0 < c) (hz : ∀ x, Z x = r → x ∈ ({r, -r} : Set ℝ))
    (ht : Tendsto (fun x => V x.1 x.2 - c * Y x.1 x.2) (inProbability P) (𝓝 0)) :
    ∀ᶠ x in inProbability P, r < Y x.1 x.2 ↔ c * r < V x.1 x.2 := by
  let T (x : ℕ × Ω) := Y x.1 x.2 - r
  have hs : Contact.Separated P T := by
    have hh := h.continuous_comp (show Continuous (fun x : ℝ => x - r) by fun_prop)
    refine Contact.Separated.of_weak (Y := T) hh ?_
    rw [Measure.map_apply_of_aemeasurable hh.aemeasurable_limit (measurableSet_singleton _)]
    have h₀ := gaussianReal_absolutelyContinuous 0 (one_ne_zero (α := NNReal))
      (show volume ({r,-r} : Set ℝ) = 0 from (Set.finite_singleton _ |>.insert _).measure_zero _)
    exact measure_mono_null (fun x hx => hz x (sub_eq_zero.mp hx)) h₀
  have hu := ht.abs.div_const c
  rw [abs_zero,zero_div] at hu
  filter_upwards [hs _ hu] with x hx
  unfold T at hx
  rw [div_lt_iff₀ hc,abs_lt] at hx
  rcases le_total (Y x.1 x.2) r with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hx
    exact iff_of_false he.not_gt (by linarith [hx.2])
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hx
    refine iff_of_true ?_ (by linarith [hx.1])
    by_contra! hh
    rw [le_antisymm hh he] at hx
    linarith [hx.1,hx.2]

private theorem Segment.record_approx (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    Tendsto (fun x => turnover D β Xs x.1 x.2 - σ * ((√x.1)⁻¹ * record G Xs A x.1 x.2))
      (inProbability P) (𝓝 0) := by
  have hg := h.standard hi h₂
  have hu : Tendsto (fun x => turnover D β Xs x.1 x.2 - clockValue D a d Xs x.1 x.2)
      (inProbability P) (𝓝 0) :=
    tendsto_inProbability_iff.mpr (h.local_approximation hiid hi ha h₂ hβ)
  let U (n : ℕ) ω := (localTime G Xs n ω - record G Xs A n ω) / √n
  have ht : Tendsto (uncurry U) (inProbability P) (𝓝 0) := by
    refine tendsto_inProbability_iff.mpr (tendstoInMeasure_of_tendsto_ae (f := U) (fun n => ?_) ?_)
    · have hm := ((hedge_signs hiid hg.meas).record_past hg.meas n).mono
        ((past hiid).le _) le_rfl
      exact (((localTime_meas hiid hg.meas n).sub hm).div_const _).aestronglyMeasurable
    · filter_upwards [jump_small hiid hg] with ω hw
      exact squeeze_zero (fun n => div_nonneg (localTime_bound G Xs n ω).1 (sqrt_nonneg _))
        (fun n => div_le_div_of_nonneg_right (localTime_bound G Xs n ω).2 (sqrt_nonneg _)) hw
  have hh := hu.add (ht.const_mul σ)
  rw [mul_zero,add_zero] at hh
  refine hh.congr fun x => ?_
  simp only [U,uncurry,clockValue]
  ring

/-- Joint crossing and terminal-weight law. For nonnegative r and
s ≤ r this is the reflected Gaussian tail at 2r−s. The two observables
have distinct marginal laws and are dependent. -/
theorem Segment.joint_tail (h : Segment D a d) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ r) :
    Tendsto (fun n => P.real {ω | σ * r < turnover D β Xs n ω ∧
      centeredTurnover D a d β Xs n ω ≤ σ * s}) atTop
      (𝓝 ((gaussianReal 0 1).real (Ioi (2*r-s)))) := by
  have hg := h.standard hi h₂
  have hb (n : ℕ) : Signs hiid A := hedge_signs hiid hg.meas
  have hp := half_pos (h.positive hi h₂)
  have h₁ := match_tail (record_limit hg hb) (r := r) hp
    (fun x he => by simp only [mem_insert_iff,mem_singleton_iff]; grind)
    (h.record_approx hiid hi ha h₂ hβ)
  have h₂' := match_tail (signed_clt hg hb) (r := s) hp
    (fun x he => by change x = s at he; simp [he]) (h.transformed hiid hi ha h₂ hβ)
  refine Contact.probability_transfer ?_ (passage hg hb hr hs)
  filter_upwards [h₁,h₂'] with x h₁x h₂x
  exact and_congr h₁x (by simpa only [not_lt] using not_congr h₂x)

end JointLaw

end Rati.SLT.Phase.Basin.Ensemble
