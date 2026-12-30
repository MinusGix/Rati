/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Tempering
import RatiSLT.Analytic.Risk
import RatiSLT.Phase.Panels
import RatiSLT.Phase.PooledMarket

/-!
# How many reports resolve a rare posterior event?

The gate can query a subset of competing basins, a bounded analytic
cost within a basin, or both. The sample and the temperature are
common to the entire panel and unobserved by the decoder.

We keep the amplitude as well as the exponential, power and logarithmic
terms in the ratio of two evidence sums. The winning basins in the two
sums can be different and may disagree even about the best achievable
loss. The stochastic assumption concerns the empirical reference
contrasts. Below the square-root scale it follows from the iid CLT.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Set Real SingularLearningTheory
open Rati.Learning Panel

variable {I J X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b : ℕ × Ω → ℝ} {t : ℕ → ℝ} {B C : Basin q}

/-- Possibly sample-dependent inverse temperature, with effective
sample size asymptotic to a deterministic scale t. -/
structure PanelClock (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ℕ × Ω → ℝ) (t : ℕ → ℝ) : Prop where
  measurable : ∀ n, AEMeasurable (fun ω => b (n, ω)) P
  grows : Tendsto t atTop atTop
  cool : Tendsto b (inProbability P) (𝓝 0)
  tracks : Tendsto (fun x => x.1 * b x / t x.1) (inProbability P) (𝓝 1)

theorem PanelClock.scale (h : PanelClock P b t) :
    Tendsto (fun x => x.1 * b x) (inProbability P) atTop := by
  refine ((h.grows.comp horizon).atTop_mul_pos one_pos h.tracks).congr' ?_
  filter_upwards [(h.grows.comp (horizon (P := P))).eventually_gt_atTop 0] with x hx
  exact mul_div_cancel₀ _ hx.ne'

theorem PanelClock.fixed {u : ℕ → ℝ} (hc : Tendsto u atTop (𝓝 0))
    (hg : Tendsto (fun n => n * u n) atTop atTop) :
    PanelClock P (fun x => u x.1) (fun n => n * u n) := by
  refine ⟨fun n => (show AEMeasurable (fun _ : Ω => u n) P from aemeasurable_const),
    hg,hc.comp horizon,?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hg.comp (horizon (P := P))).eventually_gt_atTop 0] with x hx
  exact (div_self hx.ne').symm

/-- Empirical and deterministic extensive contrasts agree to oₚ(1).
This only concerns a difference and allows large common fluctuations. -/
def Calibrated (B C : Basin q) (P : Measure Ω) [IsProbabilityMeasure P]
    (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (t : ℕ → ℝ) : Prop :=
  Tendsto (fun x => b x * (x.1 * C.fit Xs x - x.1 * B.fit Xs x) -
    t x.1 * (C.loss - B.loss)) (inProbability P) (𝓝 0)

omit [IsProbabilityMeasure q] in
theorem Calibrated.of_reference (hiid : IsIIDSample q Xs P)
    (he : B.reference =ᵐ[q] C.reference) : Calibrated B C P Xs b t := by
  refine tendsto_const_nhds.congr' (eventually_of_ae (Eventually.of_forall fun n => ?_))
  filter_upwards [ae_all_iff.mpr fun k => (hiid.measurePreserving k).quasiMeasurePreserving.ae he]
    with ω hw
  have hz : B.fit Xs (n, ω) = C.fit Xs (n, ω) :=
    congrArg (fun z : ℝ => -z / n) (Finset.sum_congr (s₁ := Finset.range n) rfl
      fun i _ => hw i)
  simp [hz, B.loss_eq_of_reference C he]

omit [IsProbabilityMeasure q] in
/-- Subcritical effective sizes allow genuinely different
misspecified references. In the case of a tie no additive precision
of the clock is required. -/
theorem Calibrated.of_small (hiid : IsIIDSample q Xs P)
    (hB : Integrable B.reference q) (hC : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q)
    (hb : Tendsto (fun x => b x * √x.1) (inProbability P) (𝓝 0))
    (he : B.loss = C.loss ∨
      Tendsto (fun x => x.1 * b x - t x.1) (inProbability P) (𝓝 0)) :
    Calibrated B C P Xs b t := by
  let U (x : ℕ × Ω) := (√x.1)⁻¹ * (∑ k ∈ Finset.range x.1, B.contrast C (Xs k x.2) -
    x.1 * (C.loss - B.loss))
  have ht : Tight P U := by
    have h := centered_clt (f := B.contrast C)
      (B.measurable_reference.sub C.measurable_reference) h₂ hiid
    rw [B.contrast_mean C hB hC] at h
    intro ε hε
    obtain ⟨M,N,hM⟩ := h.eventually_measure_norm_gt_le hε
    refine ⟨M,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ENNReal.toReal_le_of_le_ofReal hε.le (by
      simpa only [U,Real.norm_eq_abs] using hM n hn)
  have hs : Tendsto (fun x => (x.1 * b x - t x.1) * (C.loss - B.loss))
      (inProbability P) (𝓝 0) := by
    rcases he with he|he
    · simp [he]
    simpa using he.mul_const (C.loss - B.loss)
  have hv := (ht.mul_vanishing hb).add hs
  rw [add_zero] at hv
  refine hv.congr' ?_
  filter_upwards [(horizon (P := P)).eventually_gt_atTop 0] with x hx
  obtain ⟨n,ω⟩ := x
  change 0 < n at hx
  simp only [U,contrast_sum]
  field_simp
  ring

/-- Positive entries of this gap increase the required exponential
and polynomial effort. A larger multiplicity reduces it. -/
def difficulty (B C : Basin q) : Profile :=
  ⟨C.loss - B.loss, C.lam - B.lam, (C.m : ℝ) - B.m⟩

omit [IsProbabilityMeasure q] in
theorem difficulty_pos :
    (Profile.mk 0 0 0).Ahead (difficulty B C) ↔ (B.profile 1).Ahead (C.profile 1) := by
  simp only [profile, Profile.basin, Profile.Ahead, difficulty, one_mul]
  constructor <;> intro h <;> rcases h with h|⟨h,h'|⟨h',h''⟩⟩
  all_goals first | exact Or.inl (by linarith)
                  | exact Or.inr ⟨by linarith,Or.inl (by linarith)⟩
                  | exact Or.inr ⟨by linarith,Or.inr ⟨by linarith,by linarith⟩⟩

theorem PanelClock.local_energy (h : PanelClock P b t) (hiid : IsIIDSample q Xs P)
    (B : Basin q) :
    Tendsto (fun x => B.energy (b x) Xs x - B.approximation (b x) (t x.1) Xs x)
      (inProbability P) (𝓝 (-log B.amplitude)) := by
  have hg := h.grows.comp (horizon (P := P))
  have hu := B.scale_ratio hg h.tracks one_pos
  rw [one_rpow] at hu
  have ht := (B.tempering hiid h.cool h.scale).energy_limit.sub (hu.log one_ne_zero)
  rw [log_one,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 1,h.scale.eventually_gt_atTop 1] with x hx hx'
  change 1 < t x.1 at hx
  simp only [Function.comp_def,approximation,mul_div_cancel₀ _
    (show t x.1 ≠ 0 from (one_pos.trans hx).ne')]
  rw [log_div (laplaceScale_pos hx').ne' (laplaceScale_pos hx).ne']
  ring

/-- Calibrated evidence ratio, including the amplitude and the
exponential penalty for distinct minimum losses. -/
theorem Calibrated.odds (hc : Calibrated B C P Xs b t) (h : PanelClock P b t)
    (hiid : IsIIDSample q Xs P) :
    Tendsto (fun x => exp (B.energy (b x) Xs x - C.energy (b x) Xs x) /
      rarity (difficulty B C) t x.1) (inProbability P) (𝓝 (C.amplitude / B.amplitude)) := by
  have ht := (((h.local_energy hiid B).sub (h.local_energy hiid C)).sub hc).rexp
  rw [sub_zero,neg_sub_neg,exp_sub,exp_log C.amplitude_pos,exp_log B.amplitude_pos] at ht
  refine ht.congr' ?_
  filter_upwards [(h.grows.comp (horizon (P := P))).eventually_gt_atTop 1] with x hx
  change 1 < t x.1 at hx
  have hp := one_pos.trans hx
  rw [rarity,← exp_sub]
  congr 1
  simp only [approximation,laplaceScale,difficulty,Profile.realScore,
    log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos hx) _).ne',
    log_rpow hp,log_rpow (log_pos hx)]
  ring

section Pools

variable {D : I → Basin q} {v : I → ℝ} {i : I}

/-- An anchor leads among the components with positive weight. At a
strictly higher loss a simple law of large numbers suffices in place
of calibration. The zero weights can discard any subset of basins. -/
structure Anchor (D : I → Basin q) (v : I → ℝ) (i : I) (P : Measure Ω)
    [IsProbabilityMeasure P] (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (t : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ v j
  pos : 0 < v i
  best : ∀ j, 0 < v j → ¬ ((D j).profile 1).Ahead ((D i).profile 1)
  compare : ∀ j, 0 < v j → Calibrated (D i) (D j) P Xs b t ∨
    (D i).loss < (D j).loss ∧ Integrable (D i).reference q ∧ Integrable (D j).reference q

omit [IsProbabilityMeasure q] in
theorem Anchor.of_small (hiid : IsIIDSample q Xs P)
    (hb : Tendsto (fun x => b x * √x.1) (inProbability P) (𝓝 0))
    (hv : ∀ j, 0 ≤ v j) (hp : 0 < v i)
    (hbest : ∀ j, 0 < v j → ¬ ((D j).profile 1).Ahead ((D i).profile 1))
    (hI : ∀ j, 0 < v j → Integrable (D j).reference q)
    (h₂ : ∀ j, 0 < v j → (D i).loss = (D j).loss → MemLp ((D i).contrast (D j)) 2 q) :
    Anchor D v i P Xs b t := by
  refine ⟨hv,hp,hbest,fun j hj => ?_⟩
  rcases lt_trichotomy (D i).loss (D j).loss with he|he|he
  · exact .inr ⟨he,hI _ hp,hI _ hj⟩
  · exact .inl (.of_small hiid (hI _ hp) (hI _ hj) (h₂ _ hj he) hb (.inl he))
  exact (hbest j hj ((Profile.basin_ahead_iff one_pos).mpr (.inl he))).elim

omit [IsProbabilityMeasure q] in
theorem Anchor.of_shared (hiid : IsIIDSample q Xs P)
    (hv : ∀ j, 0 ≤ v j) (hp : 0 < v i)
    (hbest : ∀ j, 0 < v j → ¬ ((D j).profile 1).Ahead ((D i).profile 1))
    (hI : ∀ j, 0 < v j → Integrable (D j).reference q)
    (he : ∀ j, 0 < v j → (D i).loss = (D j).loss → (D i).reference =ᵐ[q] (D j).reference) :
    Anchor D v i P Xs b t := by
  refine ⟨hv,hp,hbest,fun j hj => ?_⟩
  rcases lt_trichotomy (D i).loss (D j).loss with hl|hl|hl
  · exact .inr ⟨hl,hI _ hp,hI _ hj⟩
  · exact .inl (.of_reference hiid (he _ hj hl))
  exact (hbest j hj ((Profile.basin_ahead_iff one_pos).mpr (.inl hl))).elim

omit [IsProbabilityMeasure q] in
theorem rarity_zero (ht : Tendsto t atTop atTop) (ha : (B.profile 1).Ahead (C.profile 1)) :
    Tendsto (rarity (difficulty B C) t) atTop (𝓝 0) := by
  have hh := (difficulty_pos.mpr ha).realGap.comp ht
  simp only [Profile.realScore,zero_mul,add_zero,sub_zero] at hh
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)

open scoped Classical in
theorem Anchor.term (h : Anchor D v i P Xs b t) (ht : PanelClock P b t)
    (hiid : IsIIDSample q Xs P) (j : I) :
    Tendsto (fun x => v j * exp ((D i).energy (b x) Xs x - (D j).energy (b x) Xs x))
      (inProbability P) (𝓝 (if (D i).profile 1 = (D j).profile 1 then
        v j * ((D j).amplitude / (D i).amplitude) else 0)) := by
  rcases (h.nonneg j).eq_or_lt with he|hp
  · simp [← he]
  rcases h.compare j hp with hc|⟨hl,hi,hj⟩
  · have hu := hc.odds ht hiid
    split
    · rename_i he
      have hz : difficulty (D i) (D j) = ⟨0,0,0⟩ := by
        simp only [profile,Profile.basin,Profile.mk.injEq,one_mul] at he
        simp only [difficulty]
        ext <;> linarith [he.1,he.2.1,he.2.2]
      simp only [hz,rarity,Profile.realScore,zero_mul,add_zero,sub_zero,neg_zero,exp_zero,
        div_one] at hu
      exact hu.const_mul _
    rename_i hn
    have ha := ((Profile.trichotomy _ _).resolve_right
      (not_or.mpr ⟨hn,h.best j hp⟩))
    have hh := (hu.mul ((rarity_zero ht.grows ha).comp horizon)).const_mul (v j)
    simp only [Function.comp_apply,rarity,mul_zero,div_mul_cancel₀ _ (exp_pos _).ne'] at hh
    exact hh
  have hi' := ((D i).tempering hiid ht.cool ht.scale).energy_scale
    ((D i).fit_tendsto hiid hi)
  have hj' := ((D j).tempering hiid ht.cool ht.scale).energy_scale
    ((D j).fit_tendsto hiid hj)
  have hh : Tendsto (fun x => (D j).energy (b x) Xs x - (D i).energy (b x) Xs x)
      (inProbability P) atTop :=
    Profile.gap_of_linear ht.scale (by simpa only [sub_div] using hj'.sub hi') (sub_pos.mpr hl)
  have he : (D i).profile 1 ≠ (D j).profile 1 := by
    intro he
    exact hl.ne (by simpa [profile, Profile.basin] using congrArg Profile.linear he)
  rw [ite_eq_right he]
  simpa only [Function.comp_apply, neg_sub, mul_zero] using
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)).const_mul (v j)

variable [Fintype I]

open scoped Classical in
/-- Total leading constant relative to one anchor. -/
def leadingMass (D : I → Basin q) (v : I → ℝ) (i : I) :=
  ∑ j, if (D i).profile 1 = (D j).profile 1 then
    v j * ((D j).amplitude / (D i).amplitude) else 0

theorem Anchor.positive (h : Anchor D v i P Xs b t) : 0 < leadingMass D v i := by
  classical
  unfold leadingMass
  have hp (j) : 0 ≤ v j * ((D j).amplitude / (D i).amplitude) :=
    mul_nonneg (h.nonneg _) (div_pos (D j).amplitude_pos (D i).amplitude_pos).le
  refine Finset.sum_pos' (fun j _ => ite_nonneg (hp j) le_rfl) ⟨i,Finset.mem_univ _,?_⟩
  simp [div_self (D i).amplitude_pos.ne',h.pos]

/-- Normalize a sum of empirical evidences by the evidence of one
leading component. Every exactly tied exponent contributes. -/
theorem Anchor.normalized (h : Anchor D v i P Xs b t) (ht : PanelClock P b t)
    (hiid : IsIIDSample q Xs P) :
    Tendsto (fun x => pooledEvidence D v (b x) Xs x.1 x.2 * exp ((D i).energy (b x) Xs x))
      (inProbability P) (𝓝 (leadingMass D v i)) := by
  refine (tendsto_finsetSum Finset.univ (fun j _ => h.term ht hiid j)).congr'
    (eventually_of_ae (Eventually.of_forall fun n => ?_))
  filter_upwards [ae_all_iff.mpr fun j =>
    ae_regular (D j).standing (D j).prior (D j).zeroSet hiid n] with ω hw
  rw [pooledEvidence, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [energy,energy,freeEnergy,freeEnergy,sub_neg_eq_add,exp_add,
    exp_log (hw j _).2]
  ring

variable [Fintype J] {E : J → Basin q} {u : J → ℝ} {j : J}

/-- Exact relative limit between two arbitrary weighted competitions,
allowing zero weights and different dimensions on the two sides. -/
theorem Anchor.ratio (hD : Anchor D v i P Xs b t) (hE : Anchor E u j P Xs b t)
    (hc : Calibrated (D i) (E j) P Xs b t) (ht : PanelClock P b t)
    (hiid : IsIIDSample q Xs P) :
    Tendsto (fun x => (pooledEvidence E u (b x) Xs x.1 x.2 /
      pooledEvidence D v (b x) Xs x.1 x.2) / rarity (difficulty (D i) (E j)) t x.1)
      (inProbability P) (𝓝 (leadingMass E u j / leadingMass D v i *
        ((E j).amplitude / (D i).amplitude))) := by
  have hu := (hE.normalized ht hiid).div (hD.normalized ht hiid) hD.positive.ne'
  refine (hu.mul (hc.odds ht hiid)).congr fun x => ?_
  simp only [Pi.div_apply,exp_sub,div_eq_mul_inv,mul_inv,rarity]
  field_simp

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_pool (D : I → Basin q) (v : I → ℝ) (hiid : IsIIDSample q Xs P)
    (hb : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (n : ℕ) :
    AEMeasurable (fun ω => pooledEvidence D v (b (n, ω)) Xs n ω) P := by
  refine Finset.aemeasurable_fun_sum Finset.univ fun i _ => ?_
  have h := adaptive_energy_measurable (D i).standing.measurable
    ((D i).prior.continuousOn.integrableOn_compact (D i).standing.compact) hiid (hb n) n
  refine aemeasurable_const.mul (h.neg.exp.congr ?_)
  filter_upwards [ae_regular (D i).standing (D i).prior (D i).zeroSet hiid n] with ω hw
  exact (congrArg exp (neg_neg _)).trans (exp_log (hw _).2)

/-- A ratio of empirical evidence sums, clipped to [0,1] for arbitrary
families. For bounded cost tilts and posterior subsets the clipping is
inactive almost surely, at every date. -/
def evidenceGate (D : I → Basin q) (E : J → Basin q) (v : I → ℝ) (u : J → ℝ)
    (hiid : IsIIDSample q Xs P) (hb : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) : Gate P where
  prob x := max 0 (min 1 (pooledEvidence E u (b x) Xs x.1 x.2 /
    pooledEvidence D v (b x) Xs x.1 x.2))
  mem _ := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  measurable n := by
    have he := (measurable_pool E u hiid hb n).div
      (measurable_pool D v hiid hb n)
    have h0 : AEMeasurable (fun _ : Ω => (0:ℝ)) P := aemeasurable_const
    have h1 : AEMeasurable (fun _ : Ω => (1:ℝ)) P := aemeasurable_const
    exact h0.sup (h1.inf he)

/-- A calibrated clock supplies the required measurability. -/
def gate (D : I → Basin q) (E : J → Basin q) (v : I → ℝ) (u : J → ℝ)
    (hiid : IsIIDSample q Xs P) (ht : PanelClock P b t) : Gate P :=
  evidenceGate D E v u hiid ht.measurable

/-- If one active component is strictly ahead of the best numerator
component, the ratio decays with all three coefficients of the gap. -/
theorem Anchor.tracks (hD : Anchor D v i P Xs b t) (hE : Anchor E u j P Xs b t)
    (hc : Calibrated (D i) (E j) P Xs b t) (ht : PanelClock P b t)
    (hiid : IsIIDSample q Xs P) (ha : ((D i).profile 1).Ahead ((E j).profile 1)) :
    (gate D E v u hiid ht).Tracks (rarity (difficulty (D i) (E j)) t)
      (leadingMass E u j / leadingMass D v i * ((E j).amplitude / (D i).amplitude)) := by
  have hp := mul_pos (div_pos hE.positive hD.positive)
    (div_pos (E j).amplitude_pos (D i).amplitude_pos)
  have hs := rarity_zero ht.grows ha
  refine ⟨hp,Eventually.of_forall fun _ => exp_pos _,hs,?_⟩
  have hh := hD.ratio hE hc ht hiid
  have hu := hh.mul (hs.comp horizon)
  simp only [Function.comp_apply,rarity,mul_zero,div_mul_cancel₀ _ (exp_pos _).ne'] at hu
  refine hh.congr' ?_
  filter_upwards [hh.eventually_const_lt hp,hu.eventually_le_const one_pos] with x hl he
  have hv := (div_pos_iff_of_pos_right (exp_pos _)).mp hl
  simp only [gate,evidenceGate, min_eq_right he, max_eq_right hv.le]

/-- An exact panel-width rule including the boundary itself. -/
theorem Anchor.separates_iff (hD : Anchor D v i P Xs b t) (hE : Anchor E u j P Xs b t)
    (hc : Calibrated (D i) (E j) P Xs b t) (ht : PanelClock P b t)
    (hiid : IsIIDSample q Xs P) (ha : ((D i).profile 1).Ahead ((E j).profile 1))
    {N : ℕ → ℕ} {w : Profile} (hN : Width t N w)
    {Y : Type*} [Fintype Y] (ν p q' : ProbDist Y ℝ) :
    let G := gate D E v u hiid ht
    let g := difficulty (D i) (E j)
    Separates (G.report ν p) (G.report ν q') N ↔
      (Novel ν p q' ∧ g.Ahead w) ∨ (p ≠ q' ∧ (multiple g 2).Ahead w) :=
  ((hD.tracks hE hc ht hiid ha).separates_iff ν p q' N).trans (hN.resolves_iff _ ν p q')

omit [IsProbabilityMeasure q] in
/-- Suppressing any components and tilting the others by any admissible
cost bounded by one gives the unmodified posterior expectation. -/
theorem gate_tilt (T : ∀ i, (D i).Tilt) {w : I → ℝ}
    (hiid : IsIIDSample q Xs P) (ht : PanelClock P b t)
    (hw : ∀ k, 0 ≤ w k ∧ w k ≤ v k) (hv : 0 < v i)
    (hu : ∀ k z, z ∈ (D k).W → (T k).cost z ≤ 1) :
    ∀ᵐ ω ∂P, ∀ n, (gate D (tilted D T) v w hiid ht).prob (n, ω) =
      pooledEvidence (tilted D T) w (b (n, ω)) Xs n ω / pooledEvidence D v (b (n, ω)) Xs n ω := by
  refine ae_all_iff.mpr fun n => ?_
  have hr (H : I → Basin q) := ae_all_iff.mpr fun k =>
    ae_regular (H k).standing (H k).prior (H k).zeroSet hiid n
  filter_upwards [hr D, hr (tilted D T)] with ω hd he
  let a := b (n, ω)
  have hp : 0 < pooledEvidence D v a Xs n ω := Finset.sum_pos'
    (fun k _ => mul_nonneg ((hw k).1.trans (hw k).2) (hd k a).2.le)
    ⟨i, Finset.mem_univ _, mul_pos hv (hd i a).2⟩
  have hl : 0 ≤ pooledEvidence (tilted D T) w a Xs n ω / pooledEvidence D v a Xs n ω :=
    div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).1 (he k a).2.le) hp.le
  have hh : pooledEvidence (tilted D T) w a Xs n ω / pooledEvidence D v a Xs n ω ≤ 1 := by
    refine (div_le_one hp).mpr (Finset.sum_le_sum fun k _ =>
      mul_le_mul (hw k).2 ?_ (he k a).2.le ((hw k).1.trans (hw k).2))
    refine integral_mono_ae (he k a).1 (hd k a).1 ?_
    filter_upwards [ae_restrict_mem (D k).standing.compact.measurableSet] with z hz
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left ((D k).prior.nonneg hz) (hu k z hz)) (exp_pos _).le
  exact (congrArg (max 0) (min_eq_right hh)).trans (max_eq_right hl)

omit [IsProbabilityMeasure q] in
theorem Anchor.singleton (B : Basin q) {w : ℝ} (hw : 0 < w) :
    Anchor (fun _ : Unit => B) (fun _ => w) () P Xs b t := by
  refine ⟨fun _ => hw.le,hw,fun _ _ => Profile.not_ahead_self _,fun _ _ => .inl ?_⟩
  simp [Calibrated]

omit [IsProbabilityMeasure q] in
/-- A distinguished basin gives exactly the usual empirical share
everywhere. The raw integral is meaningful even on exceptional inputs. -/
theorem gate_component (D : I → Basin q) (k : I) (hv : ∀ i, 0 < v i)
    (hiid : IsIIDSample q Xs P) (ht : PanelClock P b t) (x : ℕ × Ω) :
    (gate D (fun _ : Unit => D k) v (fun _ => v k) hiid ht).prob x =
      share D k v Xs x.2 (fun n => b (n, x.2)) x.1 := by
  have hm := share_mem D hv k Xs x.2 (fun n => b (n, x.2)) x.1
  obtain ⟨n,ω⟩ := x
  simp only [gate,evidenceGate,pooledEvidence,Fintype.sum_unique,share] at hm ⊢
  exact (congrArg (max 0) (min_eq_right hm.2)).trans (max_eq_right hm.1)

omit [IsProbabilityMeasure q] in
/-- Within a basin, the gate is an actual tempered posterior cost. -/
theorem Tilt.gate_eq (T : B.Tilt) (hiid : IsIIDSample q Xs P) (ht : PanelClock P b t)
    (hu : ∀ w ∈ B.W, T.cost w ≤ 1) :
    ∀ᵐ ω ∂P, ∀ n, (gate (fun _ : Unit => B) (fun _ : Unit => T.basin)
      1 1 hiid ht).prob (n, ω) = temperedCost B.p B.W B.φ T.cost (b (n, ω)) Xs n ω := by
  have he := gate_tilt (D := fun _ : Unit => B) (i := ()) (v := 1) (w := 1)
    (fun _ => T) hiid ht (fun _ => ⟨zero_le_one,le_rfl⟩) one_pos (fun _ => hu)
  simpa only [pooledEvidence,Fintype.sum_unique,Pi.one_apply,one_mul,tilted,temperedCost]
    using! he

/-- A full relative limit for the tempered posterior expectation on
a single basin. The exponent gap may be zero or purely logarithmic. -/
theorem Tilt.cost_limit (T : B.Tilt) (hiid : IsIIDSample q Xs P) (ht : PanelClock P b t) :
    Tendsto (fun x => temperedCost B.p B.W B.φ T.cost (b x) Xs x.1 x.2 /
      rarity (difficulty B T.basin) t x.1) (inProbability P)
        (𝓝 (T.basin.amplitude / B.amplitude)) := by
  have hc : Calibrated B T.basin P Xs b t := .of_reference hiid EventuallyEq.rfl
  refine (hc.odds ht hiid).congr' (eventually_of_ae (Eventually.of_forall fun n => ?_))
  filter_upwards [ae_regular B.standing B.prior B.zeroSet hiid n,
    ae_regular B.standing T.prior T.zeroSet hiid n] with ω h₁ h₂
  simp only [energy,freeEnergy,neg_sub_neg,exp_sub,temperedCost]
  simp only [Tilt.basin,exp_log (h₂ (b (n, ω))).2,exp_log (h₁ (b (n, ω))).2]

end Pools
end Rati.SLT.Phase.Basin
