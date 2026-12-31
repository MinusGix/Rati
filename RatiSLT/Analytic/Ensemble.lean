/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PredictiveBounds
import Rati.Learning.Information

/-!
# Posterior revision and prediction across competing basins

The log-score advantage of the pooled predictor over drawing a basin
from today's posterior and using it for the next observation is exactly
the KL divergence from today's posterior to tomorrow's. Both come from
the actual iid Watanabe evidence, with the same power at both dates.

The probability space, basin dimensions and prior masses are arbitrary.
At power one the local errors are the vendored Bayes generalization
errors. The pooled log factor is a normalized predictive density when
the component likelihoods are normalized. The score identities do not
need that interpretation.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential LogAverage Learning

variable {I X Ω : Type*} [Fintype I] [Nonempty I] [mx : MeasurableSpace X]
  {q : Measure X} {Xs : ℕ → Ω → X} {β : ℝ} {B : Basin q}

namespace Ensemble

/-- Exact gain for any change in energies, including updates that
change the identity of the leading basin. -/
theorem advantage (F G : I → ℝ) :
    klDiv (posterior F) (posterior G) =
      ∑ i, posterior F i * (G i - F i) - (totalEnergy G - totalEnergy F) := by
  have hh : ∑ i, posterior F i * (totalEnergy G - totalEnergy F) =
      totalEnergy G - totalEnergy F := by
    rw [← Finset.sum_mul, (posterior F).sum_eq_one, one_mul]
  rw [← hh, ← Finset.sum_sub_distrib, klDiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (posterior_pos F i).ne' (posterior_pos G i).ne',
    log_posterior, log_posterior]
  ring

theorem nonneg (F G : I → ℝ) : 0 ≤ klDiv (posterior F) (posterior G) :=
  klDiv_nonneg fun i _ => (posterior_pos G i).ne'

theorem step_bound (F G : I → ℝ) :
    |totalEnergy G - totalEnergy F| ≤ ∑ i, |G i - F i| := by
  have hh (U V : I → ℝ) : totalEnergy V - totalEnergy U ≤ ∑ i, |V i - U i| := by
    have h := nonneg U V
    rw [advantage] at h
    refine (sub_nonneg.mp h).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (posterior_pos U i).le).trans
      (mul_le_of_le_one_left (abs_nonneg _) ((posterior U).le_one i))
  rw [abs_le, neg_le, neg_sub]
  exact ⟨by simpa only [abs_sub_comm (F _) (G _)] using hh G F, hh F G⟩

end Ensemble

/-- The local evidence increment charged to the next observation. -/
def forecastScore (B : Basin q) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  B.energy β Xs (n + 1, ω) - B.energy β Xs (n, ω)

theorem Valid.energy {n : ℕ} {ω : Ω} (h : B.Valid Xs (n, ω)) (β : ℝ) :
    B.energy β Xs (n, ω) = -β * (∑ i ∈ Finset.range n, B.reference (Xs i ω)) -
      log (B.relative β Xs (n, ω)) := by
  have hh : n * B.fit Xs (n, ω) = -(∑ i ∈ Finset.range n, B.reference (Xs i ω)) := by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp
    simp only [fit, empiricalNegativeLogLikelihood, reference,
      mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [energy_eq, h.log_relative, hh]
  ring

theorem Valid.forecastScore {n : ℕ} {ω : Ω} (h : B.Valid Xs (n, ω))
    (h' : B.Valid Xs (n + 1, ω)) (β : ℝ) :
    B.forecastScore β Xs n ω = -β * B.reference (Xs n ω) -
      log (B.prediction β Xs n ω (Xs n ω)) := by
  rw [Basin.forecastScore, h.energy, h'.energy, Finset.sum_range_succ, B.prediction_update,
    Real.log_div (h'.positive _).ne' (h.positive _).ne']
  ring

variable [m : MeasurableSpace Ω] {P : Measure Ω} (B)

theorem energy_past (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    AEStronglyMeasurable[past hiid n] (fun ω => B.energy β Xs (n, ω)) P := by
  have hh : Measurable[past hiid n] (fun ω => -β *
      (∑ i ∈ Finset.range n, B.reference (Xs i ω)) - log (B.relative β Xs (n, ω))) := by
    have hr := B.relative_predictable hiid n (b := fun _ => β) measurable_const
    have hp (i) (hi : i < n) := observed hiid hi
    let : MeasurableSpace Ω := past hiid n
    exact (measurable_const.mul (Finset.measurable_fun_sum _ fun i hi =>
      B.measurable_reference.comp (hp i (Finset.mem_range.mp hi)))).sub hr.log
  exact hh.aestronglyMeasurable.congr ((B.ae_valid hiid).mono fun _ hw => ((hw n).energy _).symm)

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem forecastScore_integrable (hiid : IsIIDSample q Xs P)
    (hi : Integrable B.reference q) (β : ℝ) (n : ℕ) : Integrable (B.forecastScore β Xs n) P :=
  ((((hiid.measurePreserving n).integrable_comp_of_integrable hi).const_mul (-β)).sub
    (B.prediction_integrable hiid β n)).congr
      ((B.ae_valid hiid).mono fun _ hw => ((hw n).forecastScore (hw _) _).symm)

theorem conditional_forecastScore (hiid : IsIIDSample q Xs P)
    (hi : Integrable B.reference q) (β : ℝ) (n : ℕ) :
    P[B.forecastScore β Xs n | past hiid n] =ᵐ[P] fun ω =>
      β * B.loss + B.predictiveLoss β Xs n ω := by
  let f (ω) := -β * B.reference (Xs n ω)
  have hf : Integrable f P :=
    ((hiid.measurePreserving n).integrable_comp_of_integrable hi).const_mul _
  have hh := fresh_mean hiid n (f := fun _ x => -β * B.reference x)
    (measurable_const.mul (B.measurable_reference.comp measurable_snd)) hf
  have he : B.forecastScore β Xs n =ᵐ[P]
      f - fun ω => log (B.prediction β Xs n ω (Xs n ω)) :=
    (B.ae_valid hiid).mono fun _ hw => (hw n).forecastScore (hw _) _
  refine (condExp_congr_ae he).trans ((condExp_sub hf
    (B.prediction_integrable hiid β n) _).trans ?_)
  filter_upwards [hh, B.conditional_prediction hiid β n] with ω ha hb
  rw [Pi.sub_apply, ha, hb, Pi.neg_apply, integral_const_mul]
  change _ = β * (-(∫ x, B.reference x ∂q)) + _
  ring

theorem energy_L1 (hiid : IsIIDSample q Xs P) (hi : Integrable B.reference q)
    (β : ℝ) (n : ℕ) : Integrable (fun ω => B.energy β Xs (n, ω)) P := by
  induction n with
  | zero =>
    exact (integrable_const (-log B.mass)).congr
      ((B.ae_valid hiid).mono fun _ hw => by
        dsimp only; rw [(hw 0).energy]; simp [relative, normalizedEvidence, mass])
  | succ n ih =>
    refine ((B.forecastScore_integrable hiid hi β n).add ih).congr (.of_forall fun ω => ?_)
    simp [forecastScore]

namespace Ensemble
variable (D : I → Basin q)

section Scores
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [MeasurableSpace Ω]

def law (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  posterior (energies D β Xs (n, ω))

def pooled (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  totalEnergy (energies D β Xs (n, ω))

def score (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  pooled D β Xs (n+1) ω - pooled D β Xs n ω

/-- KL in the forward time direction. The expectation inside KL is
taken at the old weights. -/
def change (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  klDiv (law D β Xs n ω) (law D β Xs (n+1) ω)

theorem change_nonneg (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    0 ≤ change D β Xs n ω := nonneg _ _

theorem change_score (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    change D β Xs n ω =
      ∑ i, law D β Xs n ω i * (D i).forecastScore β Xs n ω - score D β Xs n ω :=
  advantage _ _

/-- Pool the fresh likelihoods themselves. Absolute scores use a
different reference density in each summand. -/
def forecast (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (x : X) :=
  ∑ i, law D β Xs n ω i *
    (exp (β * (D i).reference x) * (D i).prediction β Xs n ω x)

theorem forecast_update {n : ℕ} {ω : Ω} (h : ∀ i k, (D i).Valid Xs (k, ω)) (β : ℝ) :
    forecast D β Xs n ω (Xs n ω) = exp (-score D β Xs n ω) := by
  rw [score, pooled, pooled, neg_sub]
  change _ = evidenceRatio _ _
  rw [evidenceRatio_expect, ProbDist.expect]
  refine Finset.sum_congr rfl fun i _ => congrArg (law D β Xs n ω i * ·) ?_
  have hp : 0 < (D i).prediction β Xs n ω (Xs n ω) := by
    rw [prediction_update]
    exact div_pos ((h i _).positive _) ((h i _).positive _)
  rw [← exp_log hp, ← exp_add]
  congr 1
  unfold energies
  have he := (h i n).forecastScore (h i _) β
  unfold forecastScore at he
  linarith

/-- Conditional cost of sampling a basin, before seeing observation n. -/
def sampled (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ i, law D β Xs n ω i * (β * (D i).loss + (D i).predictiveLoss β Xs n ω)

end Scores

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem law_past (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) (i : I) :
    AEStronglyMeasurable[past hiid n] (fun ω => law D β Xs n ω i) P := by
  have hm (j) := (D j).energy_past hiid β n
  let g (j : I) := (hm j).mk _
  have hg : StronglyMeasurable[past hiid n] (fun ω => posterior (fun j => g j ω) i) := by
    let : MeasurableSpace Ω := past hiid n
    have ha (j) : Measurable (g j) := (hm j).stronglyMeasurable_mk.measurable
    simp only [posterior_apply]
    exact ((ha i).neg.exp.div (Finset.measurable_fun_sum _ fun j _ =>
      (ha j).neg.exp)).stronglyMeasurable
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun j => (hm j).ae_eq_mk] with ω hw
  exact congrArg (fun E => posterior E i) (funext fun j => (hw j).symm)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem weighted (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) (i : I) {f : Ω → ℝ}
    (hf : Integrable f P) : Integrable (fun ω => law D β Xs n ω i * f ω) P :=
  hf.bdd_mul ((law_past D hiid β n i).mono ((past hiid).le _))
    (.of_forall fun ω => show ‖law D β Xs n ω i‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg ((law _ _ _ _ _).nonneg _)]
      exact (law _ _ _ _ _).le_one _)

theorem pooled_integrable (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (β : ℝ) (n : ℕ) :
    Integrable (pooled D β Xs n) P := by
  have h (i) := (D i).energy_L1 hiid (hi i) β n
  have hm : AEMeasurable (pooled D β Xs n) P :=
    (Finset.aemeasurable_fun_sum _ fun i _ => (h i).aemeasurable.neg.exp).log.neg
  let c := totalEnergy (0 : I → ℝ)
  have he : Integrable (fun ω => ∑ i, |(D i).energy β Xs (n, ω)|) P :=
    integrable_finsetSum _ fun i _ => (h i).abs
  have hd : Integrable (fun ω => pooled D β Xs n ω - c) P := by
    refine he.mono' (hm.sub aemeasurable_const).aestronglyMeasurable (.of_forall fun ω => ?_)
    simpa only [Real.norm_eq_abs, Pi.zero_apply, sub_zero, c, pooled, energies] using
      step_bound (0 : I → ℝ) (energies D β Xs (n, ω))
  exact (hd.add (integrable_const c)).congr (Eventually.of_forall fun ω => sub_add_cancel _ _)

theorem score_integrable (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (β : ℝ) (n : ℕ) :
    Integrable (score D β Xs n) P :=
  (pooled_integrable D hiid hi β (n+1)).sub (pooled_integrable D hiid hi β n)

theorem change_integrable (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (β : ℝ) (n : ℕ) :
    Integrable (change D β Xs n) P := by
  simp only [funext (change_score D β Xs n)]
  exact (integrable_finsetSum _ fun i _ => weighted D hiid β n i
    ((D i).forecastScore_integrable hiid (hi i) β n)).sub (score_integrable D hiid hi β n)

theorem sampled_integrable (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    Integrable (sampled D β Xs n) P :=
  integrable_finsetSum _ fun i _ => weighted D hiid β n i
    ((integrable_const _).add ((D i).loss_integrable hiid β n))

/-- The conditional expected cost of sampling a basin decomposes into
the conditional loss of the pooled forecast and the conditional mean
movement of the posterior in KL. -/
theorem conditional_change (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (β : ℝ) (n : ℕ) :
    P[change D β Xs n | past hiid n] =ᵐ[P]
      sampled D β Xs n - P[score D β Xs n | past hiid n] := by
  let F (i : I) (ω) := law D β Xs n ω i
  let G (i : I) := (D i).forecastScore β Xs n
  let Z (i) := F i * G i
  have hg (i) : Integrable (G i) P := (D i).forecastScore_integrable hiid (hi i) β n
  have hz (i) : Integrable (Z i) P := weighted D hiid β n i (hg i)
  have he : change D β Xs n = (∑ i, Z i) - score D β Xs n := by
    ext ω
    rw [change_score, Pi.sub_apply, Finset.sum_apply]
    rfl
  have hh (i) : P[Z i | past hiid n] =ᵐ[P] fun ω =>
      F i ω * (β * (D i).loss + (D i).predictiveLoss β Xs n ω) := by
    refine (condExp_mul_of_aestronglyMeasurable_left (law_past D hiid β n i)
      (hz i) (hg i)).trans ?_
    filter_upwards [(D i).conditional_forecastScore hiid (hi i) β n] with ω hw
    exact congrArg (F i ω * ·) hw
  rw [he]
  refine (condExp_sub (integrable_finsetSum' _ (fun i _ => hz i))
    (score_integrable D hiid hi β n) _).trans ?_
  filter_upwards [condExp_finsetSum (s := Finset.univ) (f := Z) (fun i _ => hz i)
    (past hiid n), ae_all_iff.mpr hh] with ω hw hw'
  rw [Pi.sub_apply, hw, Finset.sum_apply, Pi.sub_apply]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => hw' i)

omit [Nonempty I] [MeasurableSpace Ω] [IsProbabilityMeasure q] in
/-- On a fixed sample path the total realized cost telescopes exactly. -/
theorem accumulated (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range n, score D β Xs k ω = pooled D β Xs n ω - pooled D β Xs 0 ω :=
  Finset.sum_range_sub (fun k => pooled D β Xs k ω) n

theorem mean_change (hiid : IsIIDSample q Xs P) (hi : ∀ i, Integrable (D i).reference q)
    (β : ℝ) (n : ℕ) :
    (∫ ω, change D β Xs n ω ∂P) = (∫ ω, sampled D β Xs n ω ∂P) -
      ((∫ ω, pooled D β Xs (n+1) ω ∂P) - ∫ ω, pooled D β Xs n ω ∂P) := by
  rw [← integral_condExp ((past hiid).le n), integral_congr_ae (conditional_change D hiid hi β n)]
  simp only [Pi.sub_apply]
  rw [integral_sub (sampled_integrable D hiid β n) integrable_condExp,
    integral_condExp ((past hiid).le n)]
  exact congrArg (_ - ·) (integral_sub (pooled_integrable D hiid hi β (n+1))
    (pooled_integrable D hiid hi β n))

/-- For any horizon, the cumulative KL motion is exactly the saving
from pooling plus the costs of the sampled forecasts. -/
theorem cumulative (hiid : IsIIDSample q Xs P) (hi : ∀ i, Integrable (D i).reference q)
    (β : ℝ) (n : ℕ) (b : ℝ) :
    (∑ k ∈ Finset.range n, ∫ ω, change D β Xs k ω ∂P) =
      b * n - (∫ ω, pooled D β Xs n ω ∂P) + (∫ ω, pooled D β Xs 0 ω ∂P) +
        ∑ k ∈ Finset.range n, ((∫ ω, sampled D β Xs k ω ∂P) - b) := by
  simp only [mean_change D hiid hi β]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => ∫ ω, pooled D β Xs k ω ∂P),
    Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

open scoped ENNReal

omit [IsProbabilityMeasure P] in
theorem square {Y : ℕ → Ω → ℝ} (hu : UniformIntegrable Y 2 P) :
    UniformIntegrable (fun n ω => Y n ω ^ 2) 1 P := by
  have he (n) (s : Set Ω) : eLpNorm (fun ω => Y n ω ^ 2) 1 (P.restrict s) =
      eLpNorm (Y n) 2 (P.restrict s) ^ 2 := by
    have h := eLpNorm_norm_rpow (μ := P.restrict s) (p := 1) (Y n)
      (hu.aestronglyMeasurable n).restrict
      (by norm_num : (0:ℝ) < 2)
    norm_num [Real.norm_eq_abs, sq_abs] at h
    exact h
  refine ⟨unifIntegrable_iff.mpr ?_, lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.pow_lt_top (n := 2) hu.iSup_eLpNorm_lt)⟩
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := unifIntegrable_iff.mp hu.unifIntegrable (ε ^ (1/2:ℝ))
      (ENNReal.rpow_pos_of_nonneg hε (by norm_num))
    refine ⟨δ,hδ,fun n s hs => ?_⟩
    rw [he]
    refine (pow_le_pow_left₀ zero_le (hd n s hs) 2).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  · simpa only [Measure.restrict_univ] using (he n univ).le.trans
      (pow_le_pow_left₀ zero_le (le_iSup (fun i => eLpNorm (Y i) 2 (P.restrict univ)) n) 2)

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
private theorem price (F : I → ℝ) (i a : I) :
    posterior F i * (F i - F a) ≤ 1 := by
  have h := add_one_le_exp (F i - F a)
  have hw := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (zero_le_one : (0:ℝ) ≤ 1) |>.trans h) (posterior_pos F i).le
  rw [← odds, mul_div_cancel₀ _ (posterior_pos F i).ne'] at hw
  exact hw.trans ((posterior F).le_one a)

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
private theorem barrier (F : I → ℝ) (i a : I) {c d b z n : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (h : 2 * c * n ≤ F i - F a + d + b * (√n * z)) :
    |n * posterior F i| ≤ c⁻¹ * (1 + d + (b^2/c) * z^2) := by
  have h₀ : b * (√n * z) ≤ c*n + (b^2/c) * z^2 := by
    field_simp
    nlinarith only [sq_nonneg (c*√n - b*z), sq_nonneg (c*√n + b*z),
      congrArg (c^2 * ·) (sq_sqrt hn)]
  have hh : c*n ≤ F i - F a + (d + (b^2/c) * z^2) := by linarith
  rw [abs_of_nonneg (mul_nonneg hn (posterior_pos _ _).le), le_inv_mul_iff₀ hc]
  have hp := mul_le_of_le_one_left (show 0 ≤ d + (b^2/c) * z^2 by positivity)
    ((posterior F).le_one i)
  linarith only [mul_le_mul_of_nonneg_left hh (posterior_pos F i).le, hp, price F i a]

omit [IsProbabilityMeasure P] in
/-- The energy on the leading scale on one stream. -/
theorem per_sample (hiid : IsIIDSample q Xs P) (hi : Integrable B.reference q)
    (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => B.energy β Xs (n, ω) / n) atTop (𝓝 (β * B.loss)) := by
  filter_upwards [B.fit_ae_tendsto hiid hi, B.relative_rate hiid hβ, B.ae_valid hiid]
    with ω hf hr hv
  have h := (hf.const_mul β).add (hr.mul (Profile.log_div.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn'
  simp only [Function.comp_apply, energy_eq, (hv n).log_relative]
  field_simp
  ring

variable (a i : I)

omit [IsProbabilityMeasure P] in
/-- A positive population loss gap beats every polynomial charge on
almost every path. The reference distributions need only first moments. -/
theorem excluded_path (hiid : IsIIDSample q Xs P) (hi : ∀ j, Integrable (D j).reference q)
    (hβ : 0 < β) (hg : (D a).loss < (D i).loss) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, Tendsto (fun (n : ℕ) => (n : ℝ) ^ r * law D β Xs n ω i)
      atTop (𝓝 0) := by
  filter_upwards [per_sample (D i) hiid (hi i) hβ, per_sample (D a) hiid (hi a) hβ]
    with ω hi' ha r
  have hh := (hi'.sub ha).sub ((Profile.log_div.comp tendsto_natCast_atTop_atTop).const_mul r)
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_pos
    (show 0 < β * (D i).loss - β * (D a).loss - r * 0 by
      rw [mul_zero, sub_zero]; exact sub_pos.mpr (mul_lt_mul_of_pos_left hg hβ)) hh
  refine squeeze_zero_norm' ?_ (tendsto_exp_neg_atTop_nhds_zero.comp ht)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ho := posterior_le_odds (energies D β Xs (n, ω)) i a
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hn'.le r)
    ((law _ _ _ _ _).nonneg _))]
  refine (mul_le_mul_of_nonneg_left ho (rpow_nonneg hn'.le r)).trans_eq ?_
  rw [Real.rpow_def_of_pos hn', ← exp_add]
  simp only [Function.comp_apply, energies]
  congr 1
  field_simp
  ring

omit [IsProbabilityMeasure q] in
theorem law_integrable (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    Integrable (fun ω => law D β Xs n ω i) P := by
  simpa using weighted D hiid β n i (integrable_const (1:ℝ))

/-- Two-moment tail control of a strictly inferior basin. A large
contrast excursion costs its square. A large residual costs its first
power. Both prices are uniformly integrable at the assumed moments. -/
theorem excluded_ui (hiid : IsIIDSample q Xs P) (hi : ∀ j, Integrable (D j).reference q)
    (hβ : 0 < β) (hg : (D a).loss < (D i).loss)
    (h₂ : MemLp ((D i).contrast (D a)) 2 q) :
    UniformIntegrable (fun (n : ℕ) ω => ((n : ℝ) + 1) * law D β Xs n ω i) 1 P := by
  let c := β * ((D i).loss - (D a).loss) / 4
  have hc : 0 < c := by unfold c; have := sub_pos.mpr hg; positivity
  let f := Response.statistic q Xs ((D i).contrast (D a))
  have hu : UniformIntegrable f 2 P := Uniform.statistic_ui hiid
    ((D i).measurable_reference.sub (D a).measurable_reference) h₂
  obtain ⟨R,hR,hr,hh⟩ := (D a).uniform_residual_bound hiid hβ hβ
  obtain ⟨S,hS,hs,hk⟩ := (D i).uniform_residual_bound hiid hβ hβ
  have h₁ : UniformIntegrable (fun (_ : ℕ) (_ : Ω) => (1:ℝ)) 1 P :=
    uniformIntegrable_const le_rfl (by simp) (memLp_const _)
  have hm (B : Basin q) : ∀ᶠ n : ℕ in atTop, |B.penalty n| ≤ c * n := by
    have h : Tendsto (fun n : ℕ => B.penalty n / n) atTop (𝓝 0) :=
      (Profile.realPenalty_div _ _).comp tendsto_natCast_atTop_atTop
    filter_upwards [h.abs.eventually_le_const (by simpa using hc),
      eventually_gt_atTop 0] with n hn hn'
    rwa [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_le_iff₀ (by positivity)] at hn
  let Y (n) (ω) := c⁻¹ * (1 + (R n ω + S n ω) + β^2/c * f n ω ^ 2)
  have hy : UniformIntegrable Y 1 P := Uniform.mul (Uniform.add
    (Uniform.add h₁ (Uniform.add hR hS)) (Uniform.mul (square hu) _)) _
  refine Harmonic.scaled (f := fun n ω => law D β Xs n ω i) (law_integrable D i hiid β) hy
    (fun n ω => by unfold Y; have := hr n ω; have := hs n ω; positivity) ?_
  filter_upwards [hh,hk,hm (D a),hm (D i)] with n ha hb hm₁ hm₂
  filter_upwards [ha,hb] with ω h₁ h₂
  refine barrier _ i a hc (add_nonneg (hr n ω) (hs n ω)) (Nat.cast_nonneg _) ?_
  have he := TiltProfile.scale_stat D a hi Xs n ω i
  change √n * f n ω = _ at he
  simp only [energies, energy_eq, he]
  unfold c at hm₁ hm₂ ⊢
  linarith only [(abs_le.mp (h₁ β ⟨le_rfl,le_rfl⟩)).2,
    (abs_le.mp (h₂ β ⟨le_rfl,le_rfl⟩)).1, (abs_le.mp hm₁).2, (abs_le.mp hm₂).1]

/-- Even in expectation a strictly inferior basin has mass o(1/n).
Square integrability is required only for its difference from the
better reference. -/
theorem excluded_mean (hiid : IsIIDSample q Xs P) (hi : ∀ j, Integrable (D j).reference q)
    (hβ : 0 < β) (hg : (D a).loss < (D i).loss)
    (h₂ : MemLp ((D i).contrast (D a)) 2 q) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∫ ω, law D β Xs n ω i ∂P) atTop (𝓝 0) := by
  have hu := excluded_ui D a i hiid hi hβ hg h₂
  have hh := Harmonic.vitali (L := 0) hu.aestronglyMeasurable hu.unifIntegrable
    (tendstoInMeasure_of_tendsto_ae hu.aestronglyMeasurable (by
      filter_upwards [excluded_path D a i hiid hi hβ hg] with ω hw
      simpa only [Real.rpow_one, Real.rpow_zero, one_mul, add_mul, add_zero] using
        (hw 1).add (hw 0)))
  refine hh.congr fun n => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [sub_zero, abs_of_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ n+1)
    ((law D β Xs n ω).nonneg i))]

/-- Total mean occupancy through time n is sublogarithmic despite
unbounded reference contrasts. -/
theorem excluded_occupation (hiid : IsIIDSample q Xs P)
    (hi : ∀ j, Integrable (D j).reference q) (hβ : 0 < β) (hg : (D a).loss < (D i).loss)
    (h₂ : MemLp ((D i).contrast (D a)) 2 q) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, ∫ ω, law D β Xs k ω i ∂P) / log n)
      atTop (𝓝 0) := by
  refine unshift (negligible clock_top fun ε hε => ?_)
  have ht := excluded_mean D a i hiid hi hβ hg h₂
  filter_upwards [ht.eventually_le_const (show (0:ℝ) < ε / 3 by positivity)] with k hk
  have hp : 0 ≤ ∫ ω, law D β Xs k ω i ∂P := integral_nonneg fun _ => (law _ _ _ _ _).nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tick k) hε.le)
  rw [abs_of_nonneg hp, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp]

/-- Predictable regret in population loss of picking the local
reference according to the current posterior. -/
def regret (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ i, law D β Xs n ω i * (β * ((D i).loss - (D a).loss))

omit [IsProbabilityMeasure q] in
theorem regret_integrable (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    Integrable (regret D a β Xs n) P :=
  integrable_finsetSum _ fun i _ => weighted D hiid β n i (integrable_const _)

theorem regret_sublog (hiid : IsIIDSample q Xs P) (hi : ∀ j, Integrable (D j).reference q)
    (hβ : 0 < β) (ha : ∀ j, (D a).loss ≤ (D j).loss)
    (h₂ : ∀ j, MemLp ((D j).contrast (D a)) 2 q) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, ∫ ω, regret D a β Xs k ω ∂P) / log n)
      atTop (𝓝 0) := by
  have h (j : I) : Tendsto (fun n =>
      ((∑ k ∈ Finset.range n, ∫ ω, law D β Xs k ω j ∂P) / log n) *
        (β * ((D j).loss - (D a).loss))) atTop (𝓝 0) := by
    rcases (ha j).eq_or_lt with he | he
    · simp [he]
    simpa only [zero_mul] using (excluded_occupation D a j hiid hi hβ he (h₂ j)).mul_const
      (β * ((D j).loss - (D a).loss))
  have ht := tendsto_finsetSum (s := Finset.univ) fun j _ => h j
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr fun n => ?_
  have he (k) : (∫ ω, regret D a β Xs k ω ∂P) =
      ∑ j, (∫ ω, law D β Xs k ω j ∂P) * (β * ((D j).loss - (D a).loss)) := by
    unfold regret
    rw [integral_finsetSum _ (fun j _ => weighted D hiid β k j (integrable_const _))]
    simp only [integral_mul_const]
  simp only [he]
  rw [Finset.sum_comm (s := Finset.range n), Finset.sum_div]
  simp only [← Finset.sum_mul, div_mul_eq_mul_div]

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem sampled_error (hβ : 0 < β) (ha : ∀ j, (D a).loss ≤ (D j).loss)
    (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    |sampled D β Xs n ω - β * (D a).loss| ≤ regret D a β Xs n ω +
      ∑ j, |(D j).predictiveLoss β Xs n ω| := by
  have he : (∑ j, law D β Xs n ω j * (β * (D a).loss)) = β * (D a).loss := by
    rw [← Finset.sum_mul, (law D β Xs n ω).sum_eq_one, one_mul]
  unfold sampled regret
  conv_lhs => rhs; rw [← he]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  have hp := (law D β Xs n ω).nonneg j
  have h₁ := abs_add_le (law D β Xs n ω j * (β * ((D j).loss - (D a).loss)))
    (law D β Xs n ω j * (D j).predictiveLoss β Xs n ω)
  have h₂ := mul_nonneg hp (mul_nonneg hβ.le (sub_nonneg.mpr (ha j)))
  rw [abs_of_nonneg h₂, abs_mul (law D β Xs n ω j) ((D j).predictiveLoss _ _ _ _),
    abs_of_nonneg hp] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans
    (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ((law _ _ _ _ _).le_one _))))
  congr 1
  ring

/-- With a finite arbitrary set of competing local models, the
reference regret plus signed local errors after posterior weighting
cost O(log n), even in absolute value. -/
theorem sampled_budget (hiid : IsIIDSample q Xs P)
    (hi : ∀ j, Integrable (D j).reference q) (hβ : 0 < β)
    (ha : ∀ j, (D a).loss ≤ (D j).loss)
    (h₂ : ∀ j, MemLp ((D j).contrast (D a)) 2 q) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.range n, ∫ ω, |sampled D β Xs k ω - β * (D a).loss| ∂P) ≤
        C * log n := by
  choose R hr hR using fun j => (D j).predictive_budget hiid hβ
  refine ⟨1 + ∑ j, R j, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => hr j), ?_⟩
  filter_upwards [(regret_sublog D a hiid hi hβ ha h₂).eventually_le_const one_pos,
    eventually_gt_atTop 1] with n hn hn'
  rw [div_le_iff₀ (log_pos (by exact_mod_cast hn'))] at hn
  have hw (k : ℕ) :
      (∫ ω, |sampled D β Xs k ω - β * (D a).loss| ∂P) ≤
        (∫ ω, regret D a β Xs k ω ∂P) + ∑ j, ∫ ω, |(D j).predictiveLoss β Xs k ω| ∂P := by
    have hh (j) := ((D j).loss_integrable hiid β k).abs
    rw [← integral_finsetSum _ (fun j _ => hh j), ← integral_add
      (regret_integrable D a hiid β k) (integrable_finsetSum _ fun j _ => hh j)]
    exact integral_mono ((sampled_integrable D hiid β k).sub (integrable_const _)).abs
      ((regret_integrable D a hiid β k).add (integrable_finsetSum _ fun j _ => hh j))
      (sampled_error D a hβ ha Xs k)
  refine (Finset.sum_le_sum (fun k _ => hw k)).trans ?_
  rw [Finset.sum_add_distrib, add_mul, Finset.sum_comm (s := Finset.range n) (t := Finset.univ),
    Finset.sum_mul]
  exact add_le_add hn (Finset.sum_le_sum fun j _ => hR j n hn')

theorem sampled_small (hiid : IsIIDSample q Xs P)
    (hi : ∀ j, Integrable (D j).reference q) (hβ : 0 < β)
    (ha : ∀ j, (D a).loss ≤ (D j).loss)
    (h₂ : ∀ j, MemLp ((D j).contrast (D a)) 2 q) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      ((∫ ω, sampled D β Xs k ω ∂P) - β * (D a).loss)) / (β * √n)) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := sampled_budget D a hiid hi hβ ha h₂
  have ht := log_div_sqrt.const_mul (C/β)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hb] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (mul_nonneg hβ.le (sqrt_nonneg _)),
    div_mul_div_comm]
  refine div_le_div_of_nonneg_right (le_trans (Finset.abs_sum_le_sum_abs ..)
    (le_trans (Finset.sum_le_sum fun k _ => ?_) hn)) (by positivity)
  have hh := norm_integral_le_integral_norm (μ := P)
    (fun ω => sampled D β Xs k ω - β * (D a).loss)
  simpa only [integral_sub (sampled_integrable D hiid β k) (integrable_const _),
    integral_const, probReal_univ, one_smul, Real.norm_eq_abs] using hh

end Ensemble

open Ensemble

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {D : I → Basin q} {a : I} {Z : Ω' → I → ℝ}

/-- Total posterior motion in KL realizes exactly the Gaussian
selection gain of the optimal references, at scale β√n. All local
singular penalties and all higher-loss basins contribute lower order
terms. -/
theorem Joint.change_limit (h : Joint D a β Xs P Z Q) (hiid : IsIIDSample q Xs P)
    (hi : ∀ j, Integrable (D j).reference q) (hβ : 0 < β)
    (ha : ∀ j, (D a).loss ≤ (D j).loss)
    (h₂ : ∀ j, MemLp ((D j).contrast (D a)) 2 q) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ∫ ω, change D β Xs k ω ∂P) /
      (β * √n)) atTop (𝓝 (gain D a Z Q)) := by
  have ht := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hβ
  have hc := (tendsto_const_nhds (x := ∫ ω, pooled D β Xs 0 ω ∂P)).div_atTop ht
  have hh := (((h.mean_total hiid hi hβ ha h₂).2.add hc).add
    (sampled_small D a hiid hi hβ ha h₂))
  rw [add_zero, add_zero] at hh
  refine hh.congr fun n => ?_
  rw [cumulative D hiid hi β n (β * (D a).loss), add_div, add_div]
  simp only [pooled, Function.comp_apply]
  ring

/-- A criterion referring only to the local statistical models.
At order √n, pooling strictly beats posterior randomization exactly
when some equally optimal basin fits a different reference. -/
theorem Ensemble.gain_iff (D : I → Basin q) (a : I)
    (hiid : IsIIDSample q Xs P) (hi : ∀ j, Integrable (D j).reference q)
    (hβ : 0 < β) (ha : ∀ j, (D a).loss ≤ (D j).loss)
    (h₂ : ∀ j, MemLp ((D j).contrast (D a)) 2 q) :
    (∃ c > (0:ℝ), Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      ∫ ω, change D β Xs k ω ∂P) / (β * √n)) atTop (𝓝 c)) ↔
    ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference := by
  obtain ⟨_, _, _, _, _, h⟩ := joint D a hβ hiid hi h₂
  have ht := h.change_limit hiid hi hβ ha h₂
  rw [← h.gain_pos_iff]
  exact ⟨fun ⟨_,hc,hs⟩ => (tendsto_nhds_unique hs ht) ▸ hc, fun hg => ⟨_,hg,ht⟩⟩

end Rati.SLT.Phase.Basin
