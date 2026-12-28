/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical
import SLT.FreeEnergy

/-!
# Posterior decision rates from the analytic free-energy formula

This optional module loads the full resolution theorem. It allows arbitrary
observation spaces under SLT's standing assumptions. Apply the free-energy
formula twice, to the prior density and to the cost-weighted prior density.
The extensive random term cancels on the same data. Tightness of the two
remainders separately suffices for a two-sided rate in probability.
-/

namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : (Fin d → ℝ) → X → ℝ} {W : Set (Fin d → ℝ)} {w₀ : Fin d → ℝ}
  {φ g : (Fin d → ℝ) → ℝ} {Xs : ℕ → Ω → X} {β : ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
private theorem ae_positive_evidence (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 < evidence p W φ β Xs n ω := by
  have hW := hA.compact.measurableSet
  have hc : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (logDensityRatio p w₀ (Xs i ω)) W :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae hA.continuousOn
  filter_upwards [hc, ae_pos_at_samples hA.pos (fun i => (hiid.measurePreserving i).measurable)
    (fun i => (hiid.measurePreserving i).map_eq) n] with ω hcont hpos
  rw [evidence_eq_exp_mul_normalizedEvidence hW hpos hA.mem]
  refine mul_pos (Real.exp_pos _) ?_
  let F (w : Fin d → ℝ) := Real.exp (-(n * β * empiricalExcessLoss p w₀ Xs n ω w)) * φ w
  have hF : ContinuousOn F W := by
    have hK : ContinuousOn (empiricalExcessLoss p w₀ Xs n ω) W :=
      (continuousOn_finsetSum (Finset.range n) (fun i _ => hcont i)).div_const _
    exact (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := (n : ℝ) * β)).mul hK).neg).mul hφ.continuousOn
  have hn : 0 ≤ᵐ[volume.restrict W] F :=
    (ae_restrict_mem hW).mono fun w hw => mul_nonneg (Real.exp_pos _).le (hφ.nonneg hw)
  change 0 < ∫ w in W, F w
  rw [integral_pos_iff_support_of_nonneg_ae hn (hF.integrableOn_compact hA.compact)]
  by_contra! hzero
  have hf : ∀ᵐ w ∂volume.restrict W, F w = 0 :=
    ae_iff.mpr (nonpos_iff_eq_zero.mp hzero)
  have hsub : volume.restrict (W ∩ {w | excessLoss q p w₀ w < 1}) ≤ volume.restrict W :=
    Measure.restrict_mono Set.inter_subset_left le_rfl
  apply (hZ.sublevel_mass 1 one_pos).ne'
  have he : ∀ᵐ w ∂volume.restrict W, ENNReal.ofReal (φ w) = 0 := by
    filter_upwards [hf] with w hw
    unfold F at hw
    rw [(mul_eq_zero.mp hw).resolve_left (Real.exp_ne_zero _), ENNReal.ofReal_zero]
  calc
    _ = ∫⁻ _ in W ∩ {w | excessLoss q p w₀ w < 1}, (0 : ℝ≥0∞) :=
      lintegral_congr_ae (ae_mono hsub he)
    _ = 0 := by simp

private theorem log_expansion {l : ℝ} {m : ℕ} (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (ht : HasLLCExponentsOn (priorMeasure φ Set.univ) W (excessLoss q p w₀) l m)
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ → Ω → ℝ, ∃ B : ℝ, ∀ᶠ n in atTop,
      P {ω | B < ‖R n ω‖} ≤ ENNReal.ofReal ε ∧
      ∀ᵐ ω ∂P, freeEnergy p W φ β Xs n ω =
        n * β * empiricalNegativeLogLikelihood p Xs n ω w₀ + l * Real.log n -
        ((m : ℝ) - 1) * Real.log (Real.log n) + R n ω := by
  obtain ⟨l₀, m₀, _, _, ht₀, h⟩ := free_energy_formula q p W w₀ hA φ hφ hZ
  have hW := hA.compact.measurableSet
  have hs : IsSingularityType (excessLoss q p w₀) φ W l m :=
    (isSingularityType_iff hW (fun _ hw => hφ.nonneg hw)
      (hφ.continuousOn.aemeasurable hW)).mpr ht
  obtain ⟨rfl, rfl⟩ := ht₀.unique hs
  obtain ⟨R, he, Ω', mΩ', P', hP', Y, hY⟩ := h β hβ Ω Xs P hiid
  obtain ⟨B, N, hb⟩ := hY.eventually_measure_norm_gt_le hε
  refine ⟨R, B, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn hn'
  exact ⟨hb n hn, he n hn'⟩

/-- Posterior mean cost at inverse temperature β using SLT's actual sample
likelihood. The two evidence integrals differ only by the factor g. -/
noncomputable def temperedCost (p : (Fin d → ℝ) → X → ℝ) (W : Set (Fin d → ℝ))
    (φ g : (Fin d → ℝ) → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ℝ :=
  evidence p W (g * φ) β Xs n ω / evidence p W φ β Xs n ω

private theorem ratio_identity {x y s A l m l' m' R R' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hs : 1 < s)
    (h : -Real.log x = A + l * Real.log s - (m - 1) * Real.log (Real.log s) + R)
    (h' : -Real.log y = A + l' * Real.log s - (m' - 1) * Real.log (Real.log s) + R') :
    y / x = Real.exp (R - R') * (s ^ (l - l') * Real.log s ^ (m' - m)) := by
  have hs₀ : 0 < s := by linarith
  have hlog := Real.log_pos hs
  apply Real.log_injOn_pos (div_pos hy hx) (by rw [Set.mem_Ioi]; positivity)
  change Real.log (y / x) = _
  rw [Real.log_div hy.ne' hx.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_rpow hs₀,
    Real.log_rpow hlog]
  linarith

/-- Two-sided empirical decision rate under the full SLT hypotheses. The
prior conditions must hold separately for φ and gφ, possibly with different
singularity types. At β = 1 this is the ordinary posterior mean.
The exceptional probability tends below any prescribed tolerance. The
constants can depend on the tolerance and on β. -/
theorem temperedCost_rate {l l' : ℝ} {m m' : ℕ}
    (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hφ' : FundamentalConditionII (g * φ) W)
    (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (hZ' : ZeroSetConditions (excessLoss q p w₀) (g * φ) W)
    (ht : HasLLCExponentsOn (priorMeasure φ Set.univ) W (excessLoss q p w₀) l m)
    (ht' : HasLLCExponentsOn (priorMeasure (g * φ) Set.univ) W (excessLoss q p w₀) l' m')
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    HasRateInProbability P (temperedCost p W φ g β Xs)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ ((m' : ℝ) - m)) := by
  intro ε hε
  have hδ := half_pos hε
  obtain ⟨R, B, h⟩ := log_expansion hA hφ hZ ht hβ hiid hδ
  obtain ⟨R', B', h'⟩ := log_expansion hA hφ' hZ' ht' hβ hiid hδ
  refine ⟨Real.exp (-B - B'), Real.exp_pos _, Real.exp (B + B'), Real.exp_pos _, ?_⟩
  filter_upwards [h, h', eventually_gt_atTop (1 : ℕ)] with n hn hn' hn1
  have hbad := (measure_union_le _ _).trans (add_le_add hn.1 hn'.1)
  rw [← ENNReal.ofReal_add hδ.le hδ.le, add_halves] at hbad
  refine le_trans (measure_mono_ae ?_) hbad
  filter_upwards [hn.2, hn'.2, ae_positive_evidence hA hφ hZ hiid (β := β) n,
    ae_positive_evidence hA hφ' hZ' hiid (β := β) n] with ω hF hF' hx hy
  intro he
  by_contra hok
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, Real.norm_eq_abs] at hok
  obtain ⟨h₁, h₂⟩ := abs_le.mp hok.1
  obtain ⟨h₃, h₄⟩ := abs_le.mp hok.2
  have hs : (1 : ℝ) < n := by exact_mod_cast hn1
  have hlog := Real.log_pos hs
  have hr : 0 ≤ (n : ℝ) ^ (l - l') * Real.log n ^ ((m' : ℝ) - m) := by positivity
  apply he
  unfold temperedCost
  unfold freeEnergy at hF hF'
  rw [ratio_identity hx hy hs hF hF']
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hr,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hr⟩

/-- Existence version. The same two singularity types work for every
fixed positive inverse temperature and every IID sample of the data law. -/
theorem exists_temperedCost_rate (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hφ' : FundamentalConditionII (g * φ) W)
    (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (hZ' : ZeroSetConditions (excessLoss q p w₀) (g * φ) W) :
    ∃ (l l' : ℝ) (m m' : ℕ), 0 < l ∧ 0 < l' ∧ 1 ≤ m ∧ 1 ≤ m' ∧
      HasLLCExponentsOn (priorMeasure φ Set.univ) W (excessLoss q p w₀) l m ∧
      HasLLCExponentsOn (priorMeasure (g * φ) Set.univ) W (excessLoss q p w₀) l' m' ∧
      ∀ (β : ℝ), 0 < β → ∀ (Ω : Type*) [MeasurableSpace Ω]
        (Xs : ℕ → Ω → X) (P : Measure Ω) [IsProbabilityMeasure P], IsIIDSample q Xs P →
        HasRateInProbability P (temperedCost p W φ g β Xs)
          (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ ((m' : ℝ) - m)) := by
  obtain ⟨l, m, hl, hm, ht, _⟩ := free_energy_formula.{_, 0} q p W w₀ hA φ hφ hZ
  obtain ⟨l', m', hl', hm', ht', _⟩ := free_energy_formula.{_, 0} q p W w₀ hA (g * φ) hφ' hZ'
  have hW := hA.compact.measurableSet
  have h := (isSingularityType_iff hW (fun _ hw => hφ.nonneg hw)
    (hφ.continuousOn.aemeasurable hW)).mp ht
  have h' := (isSingularityType_iff hW (fun _ hw => hφ'.nonneg hw)
    (hφ'.continuousOn.aemeasurable hW)).mp ht'
  refine ⟨l, l', m, m', hl, hl', hm, hm', h, h', ?_⟩
  intro β hβ Ω _ Xs P _ hiid
  exact temperedCost_rate hA hφ hφ' hZ hZ' h h' hβ hiid

end Rati.SLT
