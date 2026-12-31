/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.SlowCost

/-!
# Continuous splittings of a singular prior along one sample stream

A fixed continuous factor can depend on the rate at which the loss
approaches zero. For a uniformly continuous function f into the unit
interval split Kφ into Kφ f(log(max 1 (-log K))) and its complement.
The conditional factor need not extend to zero. The two *priors*
still have continuous factors by the vanishing of K there.

The actual posterior share of the first piece tracks f(log log(nβ))
almost surely. One event works for all such profiles, modifications
and data-dependent bounded temperatures with diverging nβ. The proof
uses two analytic loss insertions and the common Watanabe fluctuation
bound. There is no assumption of an asymptotic expansion on either
part of the split.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Modification

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal

namespace Split

/-- A profile assigning a fraction of a loss-weighted prior at each
real argument. There is no convergence requirement at infinity. -/
structure Curve where
  apply : ℝ → ℝ
  uniform : UniformContinuous apply
  range : ∀ x, apply x ∈ Icc 0 1

instance : CoeFun Curve (fun _ => ℝ → ℝ) := ⟨Curve.apply⟩

def phase (x : ℝ) := log (LogWeight.clock x)

variable (f : Curve)

def Curve.factor (x : ℝ) := x * f (phase x)

theorem Curve.continuous : Continuous f.factor := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x = 0
  · subst x
    rw [ContinuousAt,show f.factor 0 = 0 by simp [factor]]
    refine squeeze_zero_norm (a := fun y : ℝ => ‖y‖) (fun y => ?_) ?_
    · rw [factor,norm_mul,Real.norm_eq_abs (f _),abs_of_nonneg (f.range _).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (f.range _).2
    simpa using (continuousAt_id (x := (0 : ℝ))).norm.tendsto
  have hp : ContinuousAt phase x :=
    (continuousAt_const.max (continuousAt_id.log h).neg).log (LogWeight.clock_pos _).ne'
  exact continuousAt_id.mul (f.uniform.continuous.continuousAt.comp hp)

variable {α : Type*} {l : Filter α} {t A : α → ℝ}

/-- Multiplicative perturbations whose logarithm is small compared
with log t do not change the phase appreciably, uniformly over
the entire log interval. -/
theorem Curve.middle (ht : Tendsto t l atTop)
    (ha : Tendsto (fun x => A x / log (t x)) l (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in l, ∀ z, exp (-A x) ≤ z → z ≤ exp (A x) →
      |f (phase (z / t x)) - f (log (log (t x)))| ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp f.uniform ε he
  obtain ⟨η,hη,hh⟩ := Metric.continuousAt_iff.mp (continuousAt_log one_ne_zero) δ hδ
  filter_upwards [ht.eventually_gt_atTop 0,(tendsto_log_atTop.comp ht).eventually_gt_atTop 2,
    ha.eventually (gt_mem_nhds hη),ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
    with x hx h₁ h₂ h₃ z hz hz'
  have ht' : 2 < log (t x) := h₁
  have hl : 0 < log (t x) := by linarith
  have h₄ := (div_lt_iff₀ hl).mp h₃
  have hz₀ := (exp_pos _).trans_le hz
  have hh₁ := log_le_log (exp_pos _) hz
  have hh₂ := log_le_log hz₀ hz'
  rw [log_exp] at hh₁ hh₂
  have h₅ : 1 ≤ log (t x) - log z := by linarith
  rw [phase,LogWeight.clock,log_div hz₀.ne' hx.ne',neg_sub,max_eq_right h₅,
    ← Real.dist_eq]
  refine (hd ?_).le
  rw [Real.dist_eq,← log_div (zero_lt_one.trans_le h₅).ne' hl.ne']
  have h₆ : dist ((log (t x) - log z) / log (t x)) 1 < η := by
    rw [Real.dist_eq,sub_div,div_self hl.ne',sub_right_comm,sub_self,zero_sub,
      abs_neg,abs_div,abs_of_pos hl]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (abs_le.mpr ⟨hh₁,hh₂⟩) hl.le) h₂
  simpa [Real.dist_eq] using hh h₆

private theorem weigh {z y c ε a : ℝ} (hz : 0 ≤ z) (hy : y ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) (he : 0 < ε)
    (h : exp (-a) ≤ z → z ≤ exp a → |y - c| ≤ ε) :
    |z * y - z * c| ≤ ε * z + exp (-a) * (1 + z^2) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hz]
  have h₁ : z * |y - c| ≤ z :=
    mul_le_of_le_one_right hz (abs_le.mpr ⟨by linarith [hy.1,hc.2],by linarith [hy.2,hc.1]⟩)
  rcases le_total (exp (-a)) z with h₂|h₂
  · rcases le_total z (exp a) with h₃|h₃
    · exact (mul_le_mul_of_nonneg_left (h h₂ h₃) hz).trans
        ((mul_comm z ε).le.trans (le_add_of_nonneg_right (by positivity)))
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ exp (-a) * z by positivity)
    rw [mul_right_comm,← exp_add,neg_add_cancel,exp_zero,one_mul] at h₄
    exact h₁.trans (h₄.trans (by nlinarith [exp_pos (-a),mul_nonneg he.le hz]))
  exact h₁.trans (h₂.trans (by nlinarith [mul_nonneg (exp_pos (-a)).le (sq_nonneg z)]))

variable {Y : Type*} [MeasurableSpace Y]

/-- Quantitative two-moment comparison under an arbitrary
probability measure. -/
theorem Curve.mean {μ : Measure Y} [IsProbabilityMeasure μ] {z : Y → ℝ} {s a ε : ℝ}
    (he : 0 < ε)
    (h : ∀ v, exp (-a) ≤ v → v ≤ exp a → |f (phase (v / s)) - f (log (log s))| ≤ ε)
    (hn : ∀ᵐ w ∂μ, 0 ≤ z w) (hi : Integrable z μ)
    (hi₂ : Integrable (fun w => z w ^ 2) μ)
    (hj : Integrable (fun w => z w * f (phase (z w / s))) μ)
    (hp : 0 < ∫ w, z w ∂μ) :
    |(∫ w, z w * f (phase (z w / s)) ∂μ) / (∫ w, z w ∂μ) - f (log (log s))| ≤
      ε + exp (-a) * (1 + ∫ w, z w ^ 2 ∂μ) / (∫ w, z w ∂μ) := by
  let c := f (log (log s))
  have h' := integral_mono_ae (hj.sub (hi.mul_const c)).abs
    ((hi.const_mul ε).add (((integrable_const 1).add hi₂).const_mul (exp (-a))))
    (hn.mono fun w hw => weigh hw (f.range _) (f.range _) he (h (z w)))
  refine le_trans (b := (ε * (∫ w, z w ∂μ) + exp (-a) * (1 + ∫ w, z w ^ 2 ∂μ)) /
    (∫ w, z w ∂μ)) ?_ (le_of_eq (by rw [add_div,mul_div_cancel_right₀ _ hp.ne']))
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  simp only [Pi.sub_apply,Pi.add_apply] at h'
  have hc : Integrable (fun w => 1 + z w ^ 2) μ := (integrable_const 1).add hi₂
  rw [integral_add (hi.const_mul ε) (hc.const_mul (exp (-a))),
    integral_const_mul,integral_const_mul,integral_add (integrable_const 1) hi₂,
    integral_const,probReal_univ,one_smul] at h'
  have hh := abs_integral_le_integral_abs.trans h'
  rw [integral_sub hj (hi.mul_const c),integral_mul_const] at hh
  exact hh

private theorem tiny {r a b s : ℝ} (hs : 0 < log s) (hr : 0 ≤ r)
    (ha : exp (-r) ≤ a) (hb : b ≤ exp r) :
    exp (-(2*r + log (log s))) * (1+b) / a ≤ 2 / log s := by
  have ha' := (exp_pos _).trans_le ha
  have hr' := one_le_exp_iff.mpr hr
  rw [div_le_iff₀ ha']
  calc
    _ ≤ exp (-(2*r + log (log s))) * (2 * exp r) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = 2 / log s * exp (-r) := by
      rw [← mul_assoc,mul_comm _ (2 : ℝ),mul_assoc,← exp_add,
        show -(2*r + log (log s)) + r = -log (log s) + -r by ring,exp_add,
        exp_neg,exp_log hs,div_eq_mul_inv,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

/-- Almost all of the size-biased law lies in a window of log radius
o(log t). This works on any filter, even if both moments fluctuate. -/
theorem Curve.track {r : α → ℝ} {μ : α → Measure Y} {z : α → Y → ℝ}
    (ht : Tendsto t l atTop) (hr : Tendsto (fun x => r x / log (t x)) l (𝓝 0))
    (h : ∀ᶠ x in l, IsProbabilityMeasure (μ x) ∧
      (∀ᵐ w ∂μ x, 0 ≤ z x w) ∧ Integrable (z x) (μ x) ∧
      Integrable (fun w => z x w ^ 2) (μ x) ∧
      Integrable (fun w => z x w * f (phase (z x w / t x))) (μ x) ∧
      0 ≤ r x ∧ exp (-r x) ≤ (∫ w, z x w ∂μ x) ∧
      (∫ w, z x w ^ 2 ∂μ x) ≤ exp (r x)) :
    Tendsto (fun x => (∫ w, z x w * f (phase (z x w / t x)) ∂μ x) /
      (∫ w, z x w ∂μ x) - f (log (log (t x)))) l (𝓝 0) := by
  have hl := tendsto_log_atTop.comp ht
  have ha : Tendsto (fun x => (2 * r x + log (log (t x))) / log (t x)) l (𝓝 0) := by
    simpa only [comp_def,mul_zero,add_zero,add_div,mul_div_assoc] using
      (hr.const_mul 2).add (Profile.log_div.comp hl)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h,hl.eventually_gt_atTop 0,f.middle ht ha (half_pos he),
    (hl.const_div_atTop (2 : ℝ)).eventually (gt_mem_nhds (half_pos he))]
    with x hx hp hm h'
  obtain ⟨hμ,hn,hi,hi₂,hj,hr',ha',hb'⟩ := hx
  rw [Real.dist_eq,sub_zero]
  refine (f.mean (half_pos he) hm hn hi hi₂ hj ((exp_pos _).trans_le ha')).trans_lt ?_
  exact (add_lt_add_of_le_of_lt (le_refl _) ((tiny hp hr' ha' hb').trans_lt h')).trans_eq
    (add_halves ε)

/-- Bounded inverse temperatures with diverging effective size
meet the pathwise scale condition, no matter how slowly the size
diverges. -/
theorem bounded {β : ℕ → ℝ} (ht : Tendsto (fun n => n * β n) atTop atTop)
    {u : ℝ} (hu : ∀ᶠ n in atTop, β n ≤ u) :
    Tendsto (fun n => β n * log (log n) / log (n * β n)) atTop (𝓝 0) := by
  have h := Profile.logLog_div_log.const_mul (u + 1)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [(tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop 0,
      (tendsto_log_atTop.comp ht).eventually_gt_atTop 0,ht.eventually_gt_atTop 0]
      with n hn ht' hp
    exact div_nonneg (mul_nonneg (pos_of_mul_pos_right hp (Nat.cast_nonneg n)).le hn) ht'.le
  filter_upwards [hu,(tendsto_log_atTop.comp ht).eventually_gt_atTop 1,
    (tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop 0,
    Profile.log_top.eventually_gt_atTop 0,ht.eventually_gt_atTop 0]
    with n hn h₁ h₂ h₃ hp
  have hx : 1 < log (n * β n) := h₁
  have hl : 0 < log (n * β n) := one_pos.trans hx
  have hb := pos_of_mul_pos_right hp (Nat.cast_nonneg n)
  have hn' := pos_of_mul_pos_left hp hb.le
  have hs := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hb)) hb.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hb.ne',mul_one] at hs
  have hg : β n * log n ≤ (u + 1) * log (n * β n) := by
    have h' := mul_le_mul_of_nonneg_right hn hl.le
    have h'' := congrArg (fun r => β n * r) (log_mul hn'.ne' hb.ne')
    linarith
  rw [← mul_div_assoc,div_le_div_iff₀ hl h₃]
  change 0 ≤ log (log n) at h₂
  linarith only [mul_le_mul_of_nonneg_right hg h₂]

end Split

open Split

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω}
  {B : Basin q} {Xs : ℕ → Ω → X}

/-- Common almost sure control for arbitrary supported modifications,
including some growing powers. -/
theorem sublogarithmic (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (M : B.Modification) (β : ℕ → ℝ),
      Tendsto (fun n => n * β n) atTop atTop →
      Tendsto (fun n => β n * log (log n) / log (n * β n)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 < M.value (β n) Xs (n,ω)) ∧
      Tendsto (fun n => |M.error (β n) (n * β n) Xs (n,ω)| / log (n * β n)) atTop (𝓝 0) := by
  obtain ⟨K,_,h⟩ := simultaneous B hiid
  filter_upwards [h] with ω hh M β ht hb
  obtain ⟨C,hC⟩ := hh M 1 1 one_pos one_pos
  have he : ∀ᶠ n in atTop, 0 < M.value (β n) Xs (n,ω) ∧
      |M.error (β n) (n * β n) Xs (n,ω)| ≤ C + K * log (log n) * β n / 2 := by
    filter_upwards [hC,ht.eventually_ge_atTop 2] with n h₁ h₂
    have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) h₂
    exact h₁ _ _ (pos_of_mul_pos_right hp (Nat.cast_nonneg _)) h₂ (mul_one _).le (mul_one _).ge
  have hl := tendsto_log_atTop.comp ht
  have h₀ := (hl.const_div_atTop C).add (hb.const_mul (K/2))
  rw [mul_zero,add_zero] at h₀
  refine ⟨he.mono fun _ h => h.1,squeeze_zero' ?_ ?_ h₀⟩
  · filter_upwards [hl.eventually_gt_atTop 0] with n hn
    exact div_nonneg (abs_nonneg _) hn.le
  filter_upwards [he,hl.eventually_gt_atTop 0] with n hn hp
  exact (div_le_div_of_nonneg_right hn.2 hp.le).trans_eq (by simp only [comp_apply]; ring)

variable (M : B.Modification) (f : Curve)

/-- Time-independent density of one part of the split. -/
def piece := (f.factor ∘ B.excess) * M.density

theorem piece_integrable : IntegrableOn (M.piece f) B.W :=
  IntegrableOn.continuousOn_mul
    (f.continuous.comp_continuousOn B.standing.conditionI.continuousOn_K)
    M.integrable B.standing.compact

omit [IsProbabilityMeasure q] in
theorem piece_nonneg : ∀ᵐ w ∂volume.restrict B.W, 0 ≤ M.piece f w := by
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet,M.nonneg] with w hw hn
  exact mul_nonneg (mul_nonneg (B.standing.rfv.excessLoss_nonneg w hw) (f.range _).1) hn

/-- Actual evidence of a component divided by total evidence of
the loss-weighted prior. No common normalization constants enter. -/
def share (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  evidence B.p B.W (M.piece f) β Xs x.1 x.2 /
    evidence B.p B.W (B.excess * M.density) β Xs x.1 x.2

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem share_eq {x : ℕ × Ω} {b : ℕ × Ω → ℝ} {s : ℝ} (hv : B.Valid Xs x)
    (hp : 0 < M.value (b x) Xs x) (hs : 0 < s) :
    let z w := s * B.excess w
    M.share f (b x) Xs x =
      (∫ w, z w * f (phase (z w / s)) ∂M.post b Xs x) / (∫ w, z w ∂M.post b Xs x) := by
  simp only [mul_div_cancel_left₀ _ hs.ne',mul_assoc]
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _ hs.ne',
    ← M.test_integral hv hp,← M.test_integral hv hp,test,test,temperedCost,temperedCost,
    div_div_div_cancel_right₀ (show evidence _ _ _ _ _ _ _ ≠ 0 from hp.ne')]
  rfl

/-- A pathwise law for every profile under every admissible schedule.
All quantifiers after the almost sure event are simultaneous. -/
theorem tracks (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (M : B.Modification), 0 < M.lam → ∀ (β : ℕ → ℝ),
      Tendsto (fun n => n * β n) atTop atTop →
      Tendsto (fun n => β n * log (log n) / log (n * β n)) atTop (𝓝 0) →
      ∀ f : Curve, Tendsto (fun n => M.share f (β n) Xs (n,ω) -
        f (log (log (n * β n)))) atTop (𝓝 0) := by
  filter_upwards [sublogarithmic B hiid,B.ae_valid hiid] with ω hw hv M h β ht hb f
  let b := fun x : ℕ × Ω => β x.1
  let s := fun n => n * β n
  let μ := fun n => M.post b Xs (n,ω)
  let z := fun n w => s n * B.excess w
  let e := fun (N : B.Modification) n => N.error (β n) (s n) Xs (n,ω)
  let L := M.byLoss h
  let Q := M.twice h
  let r := fun n => |e M n| + |e L n| + |e Q n|
  obtain ⟨hM,ha⟩ := hw M β ht hb
  obtain ⟨hL,hc⟩ := hw L β ht hb
  obtain ⟨hQ,hd⟩ := hw Q β ht hb
  have hr : Tendsto (fun n => r n / log (s n)) atTop (𝓝 0) := by
    simpa only [r,e,s,add_div,add_zero] using (ha.add hc).add hd
  refine (f.track (μ := μ) (z := z) ht hr ?_).congr' ?_
  · filter_upwards [ht.eventually_gt_atTop 0,hM,hL,hQ] with n hs h₀ h₁ h₂
    have hprob : IsProbabilityMeasure (μ n) := M.probability (b := b) (hv n) h₀
    have hk : ContinuousOn B.excess B.W := B.standing.conditionI.continuousOn_K
    have hz : ContinuousOn (z n) B.W := continuousOn_const.mul hk
    refine ⟨hprob,?_,M.integrable_test hz _,M.integrable_test (hz.pow 2) _,?_,?_,?_⟩
    · filter_upwards [M.post_ae b Xs (n,ω)] with w hw
      exact mul_nonneg hs.le (B.standing.rfv.excessLoss_nonneg w hw)
    · change Integrable (fun w => s n * B.excess w * f (phase (s n * B.excess w / s n))) (μ n)
      simp only [mul_div_cancel_left₀ _ (show 0 < s n from hs).ne',mul_assoc]
      exact M.integrable_test (continuousOn_const.mul (f.continuous.comp_continuousOn hk)) _
    · dsimp only [r]
      positivity
    obtain ⟨ha,hb⟩ := M.moments (t := fun x => s x.1) (b := b) h (hv n) hs h₀ h₁ h₂
    refine ⟨(exp_le_exp.mpr ?_).trans_eq ha.symm,hb.le.trans (exp_le_exp.mpr ?_)⟩
    · change -r n ≤ e M n - e L n
      unfold r
      linarith [neg_abs_le (e M n),le_abs_self (e L n),abs_nonneg (e Q n)]
    change e M n - e Q n ≤ r n
    unfold r
    linarith [le_abs_self (e M n),neg_abs_le (e Q n),abs_nonneg (e L n)]
  filter_upwards [ht.eventually_gt_atTop 0,hM] with n hs h₀
  exact congrArg (· - f (log (log (s n)))) (M.share_eq (b := b) f (hv n) h₀ hs).symm

/-- In particular this applies to data-dependent bounded temperatures
at all effective sample sizes tending to infinity. -/
theorem bounded_tracks (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (M : B.Modification), 0 < M.lam → ∀ (β : ℕ → ℝ),
      Tendsto (fun n => n * β n) atTop atTop →
      ∀ u : ℝ, (∀ᶠ n in atTop, β n ≤ u) →
      ∀ f : Curve, Tendsto (fun n => M.share f (β n) Xs (n,ω) -
        f (log (log (n * β n)))) atTop (𝓝 0) := by
  filter_upwards [tracks B hiid] with _ hw M h β ht _ hu
  exact hw M h β ht (bounded ht hu)

/-! ## Geometric interpretation of the split -/

open Asymptotics

/-- Volume at a loss cutoff for a density on a single basin. -/
def small (B : Basin q) (ρ : (Fin B.d → ℝ) → ℝ) :=
  sublevelVol (priorMeasure ρ univ) B.W B.excess

theorem small_integral {ρ : (Fin B.d → ℝ) → ℝ} (hi : IntegrableOn ρ B.W)
    (hn : ∀ᵐ w ∂volume.restrict B.W, 0 ≤ ρ w) (ε : ℝ) :
    small B ρ ε = ∫ w in B.W ∩ {w | B.excess w ≤ ε}, ρ w := by
  have hm := B.standing.compact.measurableSet.inter
    (measurableSet_le B.excess_measurable (measurable_const (a := ε)))
  rw [small,sublevelVol,priorMeasure,Measure.restrict_univ,withDensity_apply _ hm,
    integral_eq_lintegral_of_nonneg_ae ((ae_mono (Measure.restrict_mono_set _
      inter_subset_left)) hn) (hi.mono_set inter_subset_left).aestronglyMeasurable]

variable (h : 0 < M.lam)
include h in
private theorem volume_lower :
    ∃ C > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < small B (B.excess * M.density) ε ∧
      ε * small B M.density ε ≤ C * small B (B.excess * M.density) ε := by
  obtain ⟨a,ha,hh⟩ := M.law.1.exists_pos
  obtain ⟨b,hb,hb'⟩ := (M.byLoss h).law.2.exists_pos
  refine ⟨a*b,mul_pos ha hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,hh.bound,hb'.bound,
    llcScale_eventually_pos (lam := M.lam) (theta := M.mult),
    llcScale_eventually_pos (lam := M.lam+1) (theta := M.mult)]
    with ε he h₁ h₂ hp hq
  change 0 < ε at he
  simp only [byLoss,Real.norm_eq_abs,abs_of_nonneg (sublevelVol_nonneg _ _ _ _),
    abs_of_pos hp,abs_of_pos hq] at h₁ h₂
  refine ⟨pos_of_mul_pos_right (hq.trans_le h₂) hb.le,?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁ he.le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂ ha.le))
  unfold llcScale
  rw [rpow_add_one he.ne']
  ring

include h in
private theorem volume_estimate {ε δ a : ℝ} (he : 0 < ε) (hd : 0 < δ) (ha : 0 ≤ a)
    (hm : ∀ z, exp (-a) ≤ z → z ≤ exp a →
      |f (phase (z / ε⁻¹)) - f (log (log ε⁻¹))| ≤ δ) :
    let V := small B M.density ε
    let U := small B (B.excess * M.density) ε
    |small B (M.piece f) ε - U * f (log (log ε⁻¹))| ≤ δ * U + (ε * exp (-a)) * V := by
  let T := B.W ∩ {w | B.excess w ≤ ε}
  have ht : MeasurableSet T := B.standing.compact.measurableSet.inter
    (measurableSet_le B.excess_measurable measurable_const)
  let c := f (log (log ε⁻¹))
  have hi : IntegrableOn M.density T := M.integrable.mono_set inter_subset_left
  have hu : IntegrableOn (B.excess * M.density) T :=
    (M.byLoss h).integrable.mono_set inter_subset_left
  have hj : IntegrableOn (M.piece f) T := (M.piece_integrable f).mono_set inter_subset_left
  dsimp only
  rw [small_integral (M.piece_integrable f) (M.piece_nonneg f),
    small_integral (ρ := B.excess * M.density) (M.byLoss h).integrable (M.byLoss h).nonneg,
    small_integral M.integrable M.nonneg,← integral_mul_const,
    ← integral_sub hj (hu.mul_const c),← integral_const_mul,← integral_const_mul,
    ← integral_add (hu.const_mul δ) (hi.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (hj.sub (hu.mul_const c)).abs
    ((hu.const_mul δ).add (hi.const_mul _)) ?_)
  filter_upwards [ae_restrict_mem ht,ae_mono (Measure.restrict_mono_set volume
    (show T ⊆ B.W from inter_subset_left)) M.nonneg] with w hw hn
  have hk := B.standing.rfv.excessLoss_nonneg w hw.1
  have hle : B.excess w ≤ ε := hw.2
  have hh : B.excess w * |f (phase (B.excess w)) - c| ≤ δ * B.excess w + ε * exp (-a) := by
    rcases le_total (exp (-a)) (B.excess w / ε) with h₁|h₁
    · have hx := hm _ h₁ (((div_le_one he).mpr hle).trans (one_le_exp_iff.mpr ha))
      rw [div_inv_eq_mul,div_mul_cancel₀ _ he.ne'] at hx
      exact (mul_le_mul_of_nonneg_left hx hk).trans
        ((mul_comm _ δ).le.trans (le_add_of_nonneg_right (by positivity)))
    have hc : c ∈ Icc 0 1 := f.range _
    have hf := f.range (phase (B.excess w))
    have hb : |f (phase (B.excess w)) - c| ≤ 1 := abs_le.mpr
      ⟨by linarith [hc.2,hf.1],by linarith [hc.1,hf.2]⟩
    exact (mul_le_of_le_one_right hk hb).trans ((div_le_iff₀ he).mp h₁ |>.trans
      ((mul_comm _ ε).le.trans (le_add_of_nonneg_left (by positivity))))
  have hw' := mul_le_mul_of_nonneg_right hh hn
  simp only [piece,Pi.mul_apply,comp_apply,Curve.factor]
  rw [show B.excess w * f (phase (B.excess w)) * M.density w -
      B.excess w * M.density w * c =
      B.excess w * (f (phase (B.excess w)) - c) * M.density w by ring,
    abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hn]
  exact hw'.trans_eq (by ring)

include h in
/-- The geometric shares of the *same* components trace the same
profile at reciprocal cutoff. This needs only a two-sided volume law. -/
theorem small_tracks :
    Tendsto (fun ε => small B (M.piece f) ε / small B (B.excess * M.density) ε -
      f (log (log ε⁻¹))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := M.volume_lower h
  have ht := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have hl := tendsto_log_atTop.comp ht
  have hl' := tendsto_log_atTop.comp hl
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [self_mem_nhdsWithin,hb,hl.eventually_gt_atTop 0,hl'.eventually_ge_atTop 0,
    f.middle ht (Profile.log_div.comp hl) (half_pos hd),
    (hl.const_div_atTop C).eventually (gt_mem_nhds (half_pos hd))]
    with ε he hb hp ha hm hc
  change 0 < ε at he
  change 0 < log ε⁻¹ at hp
  have h₁ := M.volume_estimate f h he (half_pos hd) ha hm
  rw [Real.dist_eq,sub_zero,div_sub' hb.1.ne',abs_div,abs_of_pos hb.1,div_lt_iff₀ hb.1]
  refine h₁.trans_lt ?_
  have h₂ := mul_le_mul_of_nonneg_left hb.2 (exp_pos (-log (log ε⁻¹))).le
  rw [exp_neg,exp_log hp] at h₂
  have h₃ := mul_lt_mul_of_pos_right (show C / log ε⁻¹ < δ / 2 from hc) hb.1
  rw [div_eq_mul_inv] at h₃
  change δ/2 * _ + (ε * exp (-log (log ε⁻¹))) * _ < _
  rw [exp_neg,exp_log hp]
  linarith only [h₂,h₃]

include h in
/-- Equality of the two exponents to those of the total is
equivalent to a positive lower bound at late phases. -/
theorem piece_law :
    HasLLCExponentsOn (priorMeasure (M.piece f) univ) B.W B.excess (M.lam + 1) M.mult ↔
      ∃ d > (0 : ℝ), ∀ᶠ x in atTop, d ≤ f x := by
  let U := small B (B.excess * M.density)
  let V := small B (M.piece f)
  have hl : U =Θ[𝓝[>] (0 : ℝ)] llcScale (M.lam+1) M.mult := (M.byLoss h).law
  have hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < U ε := (M.volume_lower h).choose_spec.2.mono
    fun _ h => h.1
  have hn ε : 0 ≤ V ε := sublevelVol_nonneg _ _ _ _
  have ht := M.small_tracks f h
  constructor
  · intro hs
    have hi : U =O[𝓝[>] (0 : ℝ)] V := hl.1.trans hs.2
    obtain ⟨C,hC,hb⟩ := hi.exists_pos
    have hp : 0 < C⁻¹ := inv_pos.mpr hC
    refine ⟨_,half_pos hp,?_⟩
    have hh := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_exp_atTop.comp tendsto_exp_atTop)
    filter_upwards [hh.eventually hv,hh.eventually hb.bound,
      hh.eventually (ht.eventually (gt_mem_nhds (half_pos hp)))] with x h₁ h₂ h₃
    let ε := (exp (exp x))⁻¹
    change 0 < U ε at h₁
    change ‖U ε‖ ≤ C * ‖V ε‖ at h₂
    rw [Real.norm_of_nonneg h₁.le,Real.norm_of_nonneg (hn _)] at h₂
    have h₄ : C⁻¹ ≤ V ε / U ε := by
      rwa [le_div_iff₀ h₁,inv_mul_le_iff₀ hC]
    change V ε / U ε - f (log (log (exp (exp x))⁻¹⁻¹)) < C⁻¹ / 2 at h₃
    rw [inv_inv,log_exp,log_exp] at h₃
    linarith
  rintro ⟨d,hd,hd'⟩
  have h₁ := (tendsto_log_atTop.comp
    (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).eventually hd'
  have hh : ∀ᶠ ε in 𝓝[>] (0 : ℝ), V ε ≤ 2 * U ε ∧ U ε ≤ (d/2)⁻¹ * V ε := by
    filter_upwards [hv,h₁,ht.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hd))),
      ht.eventually (gt_mem_nhds one_pos)] with ε he hx ha hb
    change d ≤ f (log (log ε⁻¹)) at hx
    change -(d/2) < V ε / U ε - f (log (log ε⁻¹)) at ha
    change V ε / U ε - f (log (log ε⁻¹)) < 1 at hb
    rw [← div_le_iff₀ he,le_inv_mul_iff₀ (half_pos hd),← le_div_iff₀ he]
    constructor <;> linarith [(f.range (log (log ε⁻¹))).2]
  have hi : V =Θ[𝓝[>] (0 : ℝ)] U := by
    refine ⟨IsBigO.of_bound 2 ?_,IsBigO.of_bound ((d/2)⁻¹) ?_⟩
    · filter_upwards [hv,hh] with ε he hx
      rw [Real.norm_of_nonneg (hn _),Real.norm_of_nonneg he.le]
      exact hx.1
    filter_upwards [hv,hh] with ε he hx
    rw [Real.norm_of_nonneg (hn _),Real.norm_of_nonneg he.le]
    exact hx.2
  exact hi.trans hl

/-- The comparable case is itself an admissible prior modification. -/
def component (h : 0 < M.lam) (hp : ∃ d > (0 : ℝ), ∀ᶠ x in atTop, d ≤ f x) :
    B.Modification where
  density := M.piece f
  integrable := M.piece_integrable f
  nonneg := M.piece_nonneg f
  support := M.support.mono fun w hw he => by simp [piece,hw he]
  lam := M.lam + 1
  mult := M.mult
  law := (M.piece_law f h).mpr hp

/-- The empirical share and the hard geometric share at reciprocal
effective size merge almost surely on the entire sample stream. -/
theorem geometry (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (M : B.Modification), 0 < M.lam → ∀ (β : ℕ → ℝ),
      Tendsto (fun n => n * β n) atTop atTop →
      Tendsto (fun n => β n * log (log n) / log (n * β n)) atTop (𝓝 0) →
      ∀ f : Curve, Tendsto (fun n => M.share f (β n) Xs (n,ω) -
        small B (M.piece f) (n * β n)⁻¹ /
        small B (B.excess * M.density) (n * β n)⁻¹) atTop (𝓝 0) := by
  filter_upwards [tracks B hiid] with ω hw M h β ht hb f
  simpa only [comp_def,inv_inv,sub_sub_sub_cancel_right,sub_zero] using
    (hw M h β ht hb f).sub ((M.small_tracks f h).comp (tendsto_inv_atTop_nhdsGT_zero.comp ht))

end Rati.SLT.Phase.Basin.Modification
