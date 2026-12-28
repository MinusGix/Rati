/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingSampling

/-! # Recovering the moving loss scale from a statistic of the data

If a report tracks J times the discrepancy under local alternatives,
its distribution in the simulated records has the same power law as
the discrepancy in the truncated prior.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open Rati.Learning
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K g : W → ℝ} {F : ℕ → Ω → W → ℝ}
  {T R U J : ℕ → ℝ} {l m u v a b c B r d : ℝ}

variable {X : ℕ → Ω → ℝ} {x : ℝ}

/-- Uniform in probability under the alternatives in the moving ball.
Only the observed record is available to the report X. -/
structure TracksLoss (P : Measure Ω) (S : Set W) (K : W → ℝ) (J : ℕ → ℝ)
    (F : ℕ → Ω → W → ℝ) (X : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ n, Measurable (X n)
  tracks : ∀ δ > 0, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ w ∈ S, K w ≤ 1 / J n →
    (∫ ω in {ω | δ ≤ |X n ω - J n * K w|}, F n ω w ∂P) ≤ ε

section
variable {L : Ω → W → ℝ} {D Z : Ω → ℝ} {t C p M j ε δ : ℝ}

theorem Experiment.simulated_bounds (e : Experiment P S K t c C p M L D)
    (hS : MeasurableSet S) (hν : ν S ≠ ⊤) (hK : Measurable K)
    (hj : 0 < j) (hp : 0 < sublevelVol ν S K (1 / j))
    (ha : a ≤ 1) (hax : δ ≤ x - a) (hxb : δ ≤ b - x)
    (hε : 0 ≤ ε) (hz : Measurable Z)
    (ht : ∀ w ∈ S, K w ≤ 1 / j → (∫ ω in {ω | δ ≤ |Z ω - j * K w|}, L ω w ∂P) ≤ ε) :
    let J := simulated P ν (S ∩ {w | K w ≤ 1 / j}) L {ω | Z ω ≤ x}
    sublevelVol ν S K (a / j) / sublevelVol ν S K (1 / j) - ε ≤ J ∧
      J ≤ sublevelVol ν S K (b / j) / sublevelVol ν S K (1 / j) + ε := by
  intro J
  let T := S ∩ {w | K w ≤ 1 / j}
  let G := {ω | Z ω ≤ x}
  have hT : MeasurableSet T := hS.inter (measurableSet_le hK measurable_const)
  have hG : MeasurableSet G := measurableSet_le hz measurable_const
  have hν' : ν T ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hν.lt_top).ne
  let : IsFiniteMeasure (ν.restrict T) := ⟨by simpa using hν'.lt_top⟩
  let q := fun w => ∫ ω in G, L ω w ∂P
  have hi : IntegrableOn q T ν := (e.product (B := G) hT inter_subset_left hν').integral_prod_right
  have hm (y : ℝ) : MeasurableSet {w | K w ≤ y / j} := measurableSet_le hK measurable_const
  have hs (w) (hw : w ∈ T) : 0 ≤ᵐ[P] (fun ω => L ω w) :=
    ae_of_all _ fun ω => e.nonneg ω w hw.1
  have hu (w) (hw : w ∈ T) (U : Set Ω) (hu : ∀ ω ∈ U, δ ≤ |Z ω - j * K w|) :
      (∫ ω in U, L ω w ∂P) ≤ ε := by
    refine le_trans ?_ (ht w hw.1 hw.2)
    exact setIntegral_mono_set (e.mean w hw.1).1.integrableOn
      (ae_restrict_of_ae (hs _ hw)) (ae_of_all _ fun _ => @hu _)
  change 0 < ν.real T at hp
  change _ / ν.real T - ε ≤ (∫ w in T, q w ∂ν) / ν.real T ∧
    (∫ w in T, q w ∂ν) / ν.real T ≤ _ / ν.real T + ε
  constructor
  · rw [sub_le_iff_le_add, div_add' _ _ _ hp.ne']
    have hl : (∫ w in T, {w | K w ≤ a / j}.indicator (fun _ => (1 : ℝ)) w ∂ν) ≤
        ∫ w in T, q w + ε ∂ν := by
      refine setIntegral_mono_on ((integrable_const _).indicator (hm _))
        (hi.add (integrable_const _)) hT fun w hw => ?_
      by_cases h : K w ≤ a / j
      · rw [indicator_of_mem (show w ∈ {w | K w ≤ a / j} from h), ← (e.mean w hw.1).2,
          ← integral_add_compl hG (e.mean w hw.1).1]
        refine add_le_add le_rfl (hu w hw Gᶜ fun ω hω => ?_)
        have h₁ : x < Z ω := lt_of_not_ge hω
        have h₂ := (le_div_iff₀' hj).mp h
        exact le_trans (by linarith only [hax, h₁, h₂]) (le_abs_self _)
      rw [indicator_of_notMem (show w ∉ {w | K w ≤ a / j} from h)]
      exact add_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae (hs _ hw))) hε
    have hsub : {w | K w ≤ a / j} ⊆ {w | K w ≤ 1 / j} :=
      fun _ hw => le_trans hw (div_le_div_of_nonneg_right ha hj.le)
    rw [setIntegral_indicator (hm _), show T ∩ {w | K w ≤ a / j} = S ∩ {w | K w ≤ a / j} by
      unfold T; rw [inter_assoc, inter_eq_right.mpr hsub],
      setIntegral_const, smul_eq_mul, mul_one, integral_add hi (integrable_const _),
      setIntegral_const, smul_eq_mul, mul_comm (ν.real T) ε] at hl
    exact div_le_div_of_nonneg_right hl hp.le
  rw [div_add' _ _ _ hp.ne']
  have hl : (∫ w in T, q w ∂ν) ≤
      ∫ w in T, {w | K w ≤ b / j}.indicator (fun _ => (1 : ℝ)) w + ε ∂ν := by
    refine setIntegral_mono_on hi (((integrable_const _).indicator (hm _)).add
      (integrable_const _)) hT fun w hw => ?_
    by_cases h : K w ≤ b / j
    · rw [indicator_of_mem (show w ∈ {w | K w ≤ b / j} from h)]
      exact ((setIntegral_le_integral (e.mean w hw.1).1 (hs _ hw)).trans_eq
        (e.mean w hw.1).2).trans (le_add_of_nonneg_right hε)
    rw [indicator_of_notMem (show w ∉ {w | K w ≤ b / j} from h), zero_add]
    refine hu w hw G fun ω hω => ?_
    have h₁ : Z ω ≤ x := hω
    have h₂ := (div_lt_iff₀' hj).mp (lt_of_not_ge h)
    exact le_trans (by linarith only [hxb, h₁, h₂]) (neg_le_abs _)
  rw [integral_add ((integrable_const _).indicator (hm _)) (integrable_const _),
    setIntegral_indicator (hm _), setIntegral_const, smul_eq_mul, mul_one, setIntegral_const,
    smul_eq_mul, mul_comm (ν.real T) ε] at hl
  refine div_le_div_of_nonneg_right (hl.trans (add_le_add_left ?_ _)) hp.le
  change _ ≤ ν.real (S ∩ {w | K w ≤ b / j})
  exact measureReal_mono (fun _ hw => ⟨hw.1.1, hw.2⟩)
    ((measure_mono inter_subset_left).trans_lt hν.lt_top).ne

end
theorem simulated_shape (h : Regular P S K T F)
    (hv : HasLLCOn ν S K u v c) (hc : 0 < c) (hu : 0 ≤ u)
    (hS : MeasurableSet S) (hν : ν S ≠ ⊤) (hK : Measurable K)
    (hj : Tendsto J atTop atTop) (hz : TracksLoss P S K J F X)
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => simulated P ν (S ∩ {w | K w ≤ 1 / J n}) (F n)
      {ω | X n ω ≤ x}) atTop (𝓝 (x ^ u)) := by
  have hm := (window_volume hv zero_lt_one).comp hj
  rw [Real.one_rpow, mul_one] at hm
  have hp : ∀ᶠ n in atTop, 0 < sublevelVol ν S K (1 / J n) := by
    filter_upwards [hm.eventually (lt_mem_nhds hc), hj.eventually (eventually_gt_atTop 1)]
      with n hn hj'
    exact (zero_mul _).symm.trans_lt ((lt_div_iff₀ (laplaceScale_pos hj')).mp hn)
  have hlim (a : ℝ) (ha : 0 < a) :
      Tendsto (fun n => sublevelVol ν S K (a / J n) / sublevelVol ν S K (1 / J n))
        atTop (𝓝 (a ^ u)) := by
    have ht := ((window_volume hv ha).comp hj).div hm hc.ne'
    rw [mul_div_cancel_left₀ _ hc.ne'] at ht
    refine ht.congr' ?_
    filter_upwards [hj.eventually (eventually_gt_atTop 1)] with n hn
    exact div_div_div_cancel_right₀ (laplaceScale_pos hn).ne' _ _
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h.basic
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : 0 < ε / 4 := by positivity
  obtain ⟨a, ha, b, hb, hab⟩ := narrow_band hx.1 1 u ht
  rw [one_mul, one_mul] at hab
  have hl := Real.rpow_le_rpow ha.1.le ha.2.le hu
  have hr := Real.rpow_le_rpow hx.1.le hb.le hu
  have hd : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr ha.2) (sub_pos.mpr hb)
  filter_upwards [he, hp, hj.eventually (eventually_gt_atTop 0), hz.tracks _ hd _ ht,
    (hlim a ha.1).eventually (lt_mem_nhds (sub_lt_self _ ht)),
    (hlim b (hx.1.trans hb)).eventually (gt_mem_nhds (lt_add_of_pos_right _ ht))]
    with n hn hpn hjn hzn ha' hb'
  obtain ⟨D, hf⟩ := hn
  obtain ⟨h₁, h₂⟩ := hf.simulated_bounds hS hν hK hjn hpn (ha.2.le.trans hx.2)
    (min_le_left _ _) (min_le_right _ _) ht.le (hz.measurable n) hzn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [ha', hb', h₁, h₂, hl, hr, hab, hε]

theorem Window.record_shape (hw : Window l m T R U J)
    (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) (hc : 0 < c)
    (hz : TracksLoss P S K J F X) (hx : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => massShare P (fun ω =>
      movingCost μ (weightedPrior μ g) S (R n) (F n ω)) {ω | X n ω ≤ x})
      atTop (𝓝 (x ^ (l + r))) :=
  hw.record_limit h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv hc
    (simulated_shape h hv hc (add_nonneg hl.le hr) hS hν hK hw.narrows hz hx)

end Rati.SLT.Spike
