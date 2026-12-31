/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Cooling
import RatiSLT.Analytic.Refinement

/-!
# A delayed basin at the WBIC transition

Compare one of two equally priced basins to the union of its
competitor and a third basin. The leaders have equal population
integrals and equal linear influence. They need not have the same
empirical likelihoods, dimension, parameter space or atlas. The
third basin has the same learning coefficient and one fewer log
power. Its fixed prior odds against a leader are exp(-v).

This configuration makes the sign of the posterior majority depend
on the difference between two empirical pair statistics. The
deterministic deficit contributed by the third basin is exactly
its weighted amplitude. It participates at order 1/log n even
though its own posterior probability tends to zero.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Mixed Mixed.Pricing Mixed.Axis

variable {Ω X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B C : Basin q}

omit [IsProbabilityMeasure q] in
theorem PopulationTie.constant_poles (h : B.PopulationTie C)
    (hl : B.lam = C.lam) (hm : B.m = C.m) (d : ℕ) :
    B.momentPole 0 1 d = C.momentPole 0 1 d := by
  have hh (T : Basin q) (t : ℝ) : T.moment 0 t 1 = T.population t / laplaceScale T.lam T.m t := by
    rw [moment, T.population_eq, T.prior_integral]
    simp only [Pi.one_apply, one_mul, rpow_zero, mul_one, div_eq_inv_mul]
  simp only [momentPole, hh, h.population, hl, hm]

theorem Atlas.powerPole_primary (A : B.Atlas) {M : ℝ} {z : A.R.ChartFunctions}
    (hz : Radial.Lip A.R.toResolutionAtlas M z) (j : ℕ) :
    A.powerPole j 0 z = B.amplitude * A.radialMoment z j := by
  rw [A.powerPole_eq hz, A.exponents.1, Atlas.radialMoment, mul_div_cancel₀ _
    B.amplitude_pos.ne']

theorem Atlas.radial_two (A : B.Atlas) (z : A.R.ChartFunctions) :
    A.radialMoment z 2 = 2 * (A.varianceForm z + 2 * (A.correction z)^2) := by
  unfold Atlas.radialMoment Atlas.varianceForm Atlas.radialSquare
  norm_num
  ring

theorem Atlas.pair_covariance (A : B.Atlas) (s t : X) :
    A.pair.val s t = A.covarianceForm (A.innovation s) (A.innovation t) := rfl

/-- Transport the *sample* pair statistic along a refinement. The
product-a.e. kernel identity by itself does not include the diagonal.
Continuous evaluation on the joint feature support upgrades it to a
conull square. Only the one-point marginals of the stream are used. -/
theorem Refinement.quadratic {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (R : Refinement q ν) (A : B.Atlas) (F : (R.basin B).Atlas)
    [MeasurableSpace Ω] {P : Measure Ω} {Ys : ℕ → Ω → Y}
    (hp : ∀ i, MeasurePreserving (Ys i) P ν) :
    ∀ᵐ ω ∂P, ∀ n, F.quadraticScore Ys (n, ω) =
      A.quadraticScore (fun i => R.read ∘ Ys i) (n, ω) := by
  let V (y : Y) := (A.innovation (R.read y), F.innovation y)
  have hv : Measurable V := (A.measurable_innovation.comp R.law.measurable).prodMk
    F.measurable_innovation
  have hs : ∀ᵐ y ∂ν, V y ∈ (ν.map V).support :=
    ae_of_ae_map hv.aemeasurable Measure.support_mem_ae
  have he := Measure.ae_ae_of_ae_prod (R.pair A F)
  filter_upwards [ae_all_iff.mpr fun i =>
    (hp i).quasiMeasurePreserving.ae (hs.and he)] with ω hω n
  rw [F.quadraticScore_eq, A.quadraticScore_eq, PairKernel.statistic, PairKernel.statistic]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  let K := {u : A.R.ChartFunctions × F.R.ChartFunctions |
    F.covarianceForm (F.innovation (Ys i ω)) u.2 =
    A.covarianceForm (A.innovation (R.read (Ys i ω))) u.1}
  have hk : IsClosed K := isClosed_eq ((F.covarianceForm _).continuous.comp continuous_snd)
    ((A.covarianceForm _).continuous.comp continuous_fst)
  have hh : ∀ᵐ u ∂ν.map V, u ∈ K :=
    (ae_map_iff hv.aemeasurable hk.measurableSet).mpr (hω i).2
  have ht : V (Ys j ω) ∈ K := Measure.support_subset_of_isClosed hk hh (hω j).1
  rw [F.pair_covariance, A.pair_covariance, comp_apply, comp_apply]
  simp only [K, V, mem_ofPred_eq] at ht
  exact ht

namespace Duel

abbrev Index := Option Bool
abbrev left : Index := some true
abbrev right : Index := some false
abbrev extra : Index := none

def family (B C E : Basin q) : Index → Basin q
  | some true => B
  | some false => C
  | none => E

def charges (v : ℝ) : Index → ℝ
  | none => v
  | some _ => 0

def vote : Index → ℝ
  | some true => 1
  | _ => -1

/-- Only the two leaders need to have identical population integrals. -/
structure Matched (D : Index → Basin q) : Prop where
  identical : (D left).PopulationTie (D right)
  shared : (D left).reference =ᵐ[q] (D extra).reference
  equal : (D left).lam = (D right).lam
  pole : (D left).lam = (D extra).lam
  tied : (D left).m = (D right).m
  step : (D left).m = (D extra).m + 1

variable {D : Index → Basin q} {A : ∀ i, (D i).Atlas} {Xs : ℕ → Ω → X}

omit [IsProbabilityMeasure q] in
theorem read_vote (D : Index → Basin q) (Xs : ℕ → Ω → X) (v : ℝ)
    (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :
    Coexistence.read vote (Coexistence.empirical D Xs b (fun _ => charges v) x.1 x.2) =
      2 * Coexistence.empirical D Xs b (fun _ => charges v) x.1 x.2 left - 1 := by
  let p := posterior (energies D (b x) Xs x + charges v)
  change (∑ i, vote i * p i) = 2 * p left - 1
  have hh : (∑ i, p i) = 1 := p.sum_eq_one
  rw [Fintype.sum_option, Fintype.sum_bool] at hh ⊢
  simp only [vote, left]
  linarith

/-- Signed majority on the actual empirical evidence. -/
def majority (D : Index → Basin q) (Xs : ℕ → Ω → X) (v : ℝ) (x : ℕ × Ω) (w : ℝ) :=
  Mixed.Axis.reading D Xs (charges v) vote (1/2) x w

omit [IsProbabilityMeasure q] in
theorem majority_eq (D : Index → Basin q) (Xs : ℕ → Ω → X) (v : ℝ)
    (x : ℕ × Ω) (w : ℝ) :
    majority D Xs v x w =
      2 * Coexistence.empirical D Xs (Mixed.Axis.schedule (1/2) (fun _ => w))
        (fun _ => charges v) x.1 x.2 left - 1 := by
  exact read_vote D Xs v (Mixed.Axis.schedule (1/2) (fun _ => w)) x

/-- Compare the two quadratic statistics on one sample. -/
def gap (A : ∀ i, (D i).Atlas) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  (A left).quadraticScore Xs x - (A right).quadraticScore Xs x

def toll (D : Index → Basin q) (v : ℝ) :=
  exp (-v) * (D extra).amplitude / (D left).amplitude

theorem toll_pos (D : Index → Basin q) (v : ℝ) : 0 < toll D v :=
  div_pos (mul_pos (exp_pos _) (D extra).amplitude_pos) (D left).amplitude_pos

local notation "W" v => active D left (charges v)
local notation "G" => delay D left
local notation "d₀" v => Coexistence.contrast (active D left (charges v)) vote 0

namespace Matched

variable (h : Matched D)

include h

omit [IsProbabilityMeasure q] in
theorem ahead (i : Index) : Ahead (D left) (D i) := by
  right
  match i with
  | some true => exact ⟨.rfl, .inr ⟨rfl, le_rfl⟩⟩
  | some false => exact ⟨h.identical.common, .inr ⟨h.equal, h.tied.ge⟩⟩
  | none => exact ⟨h.shared, .inr ⟨h.pole, h.step.ge.trans' (Nat.le_succ _)⟩⟩

omit [IsProbabilityMeasure q] in
theorem active_eq (v : ℝ) (i : Index) : (W v) i = exp (-(charges v i)) := by
  have hs (j : Index) (hr : (D left).reference =ᵐ[q] (D j).reference) :
      (D left).loss = (D j).loss := congrArg Neg.neg (integral_congr_ae hr)
  rw [active, ite_eq_left]
  match i with
  | some true => exact ⟨rfl, rfl⟩
  | some false => exact ⟨hs right h.identical.common, h.equal⟩
  | none => exact ⟨hs extra h.shared, h.pole⟩

omit [IsProbabilityMeasure q] in
theorem delay_extra : G extra = 1 := by
  rw [delay, h.step, Nat.add_sub_cancel_left]

omit [IsProbabilityMeasure q] in
theorem delay_right : G right = 0 := by rw [delay, h.tied, Nat.sub_self]

theorem amplitude : (D left).amplitude = (D right).amplitude := by
  simpa only [momentPole_zero] using h.identical.constant_poles h.equal h.tied 0

theorem anchor_sum (v : ℝ) : ∑ i, anchor D (W v) G i = 2 * (D left).amplitude := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  change anchor D (W v) G extra + (anchor D (W v) G left + anchor D (W v) G right) = _
  simp only [anchor, h.delay_extra, h.delay_right, show G left = 0 by simp [delay],
    h.active_eq, ← h.amplitude]
  simp [charges, left, two_mul]

theorem constant (A : ∀ i, (D i).Atlas) (v : ℝ) (r : ℕ) (z : ChartSpace A) :
    entry A (d₀ v) G 0 r z =
      if 1 ≤ r then -exp (-v) * (D extra).momentPole 0 1 (r-1) else 0 := by
  rw [entry, Fintype.sum_option, Fintype.sum_bool]
  change (d₀ v) extra / _ * (A extra).shiftedPole (G extra) 0 r (z extra) +
    ((d₀ v) left / _ * (A left).shiftedPole (G left) 0 r (z left) +
     (d₀ v) right / _ * (A right).shiftedPole (G right) 0 r (z right)) = _
  simp only [Atlas.shifted_constant, Coexistence.contrast, h.active_eq, h.delay_extra,
    h.delay_right, show G left = 0 by simp [delay], Nat.zero_le, Nat.sub_zero, ite_true,
    h.identical.constant_poles h.equal h.tied, Nat.factorial_zero, Nat.cast_one, div_one]
  split_ifs <;> simp [charges, vote, right, extra]

theorem deficit (A : ∀ i, (D i).Atlas) (v : ℝ) :
    -entry A (d₀ v) G 0 1 0 = (D left).amplitude * toll D v := by
  rw [h.constant A v, ite_eq_left le_rfl, Nat.sub_self, momentPole_zero, neg_mul, neg_neg,
    toll, mul_div_cancel₀ _ (D left).amplitude_pos.ne']

omit [IsProbabilityMeasure q] in
theorem leading (A : ∀ i, (D i).Atlas) (v : ℝ) (j : ℕ) (z : ChartSpace A) :
    entry A (d₀ v) G j 0 z =
      ((A left).powerPole j 0 (z left) - (A right).powerPole j 0 (z right)) / j.factorial := by
  rw [entry, Fintype.sum_option, Fintype.sum_bool]
  change (d₀ v) extra / _ * (A extra).shiftedPole (G extra) j 0 (z extra) +
    ((d₀ v) left / _ * (A left).shiftedPole (G left) j 0 (z left) +
     (d₀ v) right / _ * (A right).shiftedPole (G right) j 0 (z right)) = _
  simp only [Atlas.shiftedPole, Coexistence.contrast, h.active_eq, h.delay_extra,
    h.delay_right, show G left = 0 by simp [delay]]
  simp [vote, charges, left, right]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (hiid : IsIIDSample q Xs P) (he : (A left).influence =ᵐ[q] (A right).influence)

include hiid he

/-- The factorial in Taylor degree two cancels the factor two
between the radial second moment and the variance correction.
Matching first moments is essential for this cancellation. -/
theorem coefficients (v : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, entry A (d₀ v) G 1 0 (fields A Xs n ω) = 0 ∧
      entry A (d₀ v) G 2 0 (fields A Xs n ω) = (D left).amplitude * gap A Xs (n, ω) := by
  filter_upwards [(A left).field_regular hiid n, (A right).field_regular hiid n,
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae he]
    with ω hL hR hh
  obtain ⟨_, hl⟩ := hL
  obtain ⟨_, hr⟩ := hR
  have hs : (A left).score Xs (n, ω) = (A right).score Xs (n, ω) := by
    simp only [Atlas.score_eq, show ∀ i,
      (A left).influence (Xs i ω) = (A right).influence (Xs i ω) from hh]
  unfold Atlas.score at hs
  simp only [h.leading, fields, (A left).powerPole_primary hl, (A right).powerPole_primary hr,
    ← h.amplitude, Atlas.radial_one, Atlas.radial_two, hs, sub_self, zero_div, true_and,
    gap, Atlas.quadraticScore]
  norm_num [Nat.factorial]
  ring

theorem two_terms (v : ℝ) : TwoTerms A (d₀ v) G (1/2) 2 1 := by
  refine TwoTerms.unit (by norm_num) (by decide) (by norm_num) ?_ ?_
  · exact neg_pos.mp ((h.deficit A v).symm ▸
      mul_pos (D left).amplitude_pos (toll_pos D v))
  intro i hi
  interval_cases i
  · refine ⟨univ, univ_mem, fun _ _ _ _ => ?_⟩
    rw [h.constant]
    simp
  obtain ⟨μ, hμ, hc⟩ := chart_law A hiid
  rw [Mixed.vanishes_iff hc hiid]
  exact (hc.exact_iff hiid ((chartCover A).closed_preimage
    (regular_entry A (d₀ v) G 1 0) (isClosed_singleton (x := (0:ℝ))))).mpr
      fun n => (h.coefficients hiid he v n).mono fun _ hx => hx.1

/-- A version of the quadratic gain on the Gaussian space.
Any allowed chart law has the same gain distribution. -/
def gain (A : ∀ i, (D i).Atlas) (v : ℝ) (z : ChartSpace A) :=
  entry A (d₀ v) G 2 0 z / (D left).amplitude

variable {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] (hc : ChartLaw A Xs P μ)

include hc

theorem gain_law (v : ℝ) : TendstoInDistribution (fun n ω => gap A Xs (n, ω)) atTop
    (gain A v) (fun _ => P) μ := by
  have hv : (chartCover A).Regular (gain A v) :=
    fun n => (regular_entry A (d₀ v) G 2 0 n).div_const _
  refine (hc.map_regular hiid hv).congr ?_ .rfl
  intro n
  filter_upwards [h.coefficients hiid he v n] with ω hw
  rw [comp_apply, gain, hw.2, mul_div_cancel_left₀ _ (D left).amplitude_pos.ne']

/- A calibrated majority law for any supplied weak limit of
the observable pair-statistic gap. -/
variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν] {Z : T → ℝ}
  (hz : TendstoInDistribution (fun n ω => gap A Xs (n, ω)) atTop Z (fun _ => P) ν)
  {l r w : ℝ}

include hz

theorem distribution (v : ℝ) {S : Set ℝ} (hs : MeasurableSet S) :
    μ.real (gain A v ⁻¹' S) = ν.real (Z ⁻¹' S) := by
  have hg := h.gain_law hiid he hc v
  have hv : μ.map (gain A v) = ν.map Z :=
    congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ))
      (tendsto_nhds_unique hg.tendsto hz.tendsto)
  rw [measureReal_def, measureReal_def, ← Measure.map_apply_of_aemeasurable
    hg.aemeasurable_limit hs, hv, Measure.map_apply_of_aemeasurable hz.aemeasurable_limit hs]

omit hc

omit h hiid he hz [IsProbabilityMeasure q] in
private theorem levels_aux {a b c s : ℝ} (ha : 0 < a) :
    a * b / s < c ↔ b / s < c / a := by
  rw [mul_div_assoc, lt_div_iff₀' ha]

/-- The strict majority probability has a tail formula at every
positive multiplier. -/
theorem majority_law (v : ℝ) (hw : 0 < w) :
    Tendsto (fun n => P.real {ω | 0 < majority D Xs v (n, ω) w}) atTop
      (𝓝 (ν.real {t | toll D v / w^2 < Z t})) := by
  obtain ⟨μ, hμ, hc⟩ := chart_law A hiid
  have ht := (h.two_terms hiid he v).decision hc hiid h.ahead hw
  rw [h.deficit A v] at ht
  simp only [levels_aux (D left).amplitude_pos] at ht
  have hh := h.distribution hiid he hc hz v (measurableSet_Ioi (a := toll D v / w^2))
  change μ.real {z | toll D v / w^2 < gain A v z} = ν.real {t | toll D v / w^2 < Z t} at hh
  rw [← hh]
  exact ht

/-- Both strict decisions occur at the predicted interval
probability, for arbitrary fixed odds of the third basin. -/
theorem switches (v : ℝ) (hl : 0 < l) (hlr : l ≤ r) :
    Tendsto (fun n => P.real {ω |
      (∃ w ∈ Icc l r, majority D Xs v (n, ω) w < 0) ∧
      (∃ w ∈ Icc l r, 0 < majority D Xs v (n, ω) w)}) atTop
      (𝓝 (ν.real {t | Z t ∈ Ioo (toll D v / r^2) (toll D v / l^2)})) := by
  obtain ⟨μ, hμ, hc⟩ := chart_law A hiid
  have ht := (h.two_terms hiid he v).switch_probability hc hiid h.ahead hl hlr
  rw [h.deficit A v] at ht
  have ha := (D left).amplitude_pos
  have hh := h.distribution hiid he hc hz v (measurableSet_Ioo
    (a := toll D v / r^2) (b := toll D v / l^2))
  simp only [mem_Ioo, mul_div_assoc] at ht
  unfold Set.preimage at hh
  rw [← hh]
  simpa only [flips, majority, gain, mem_Ioo, div_lt_iff₀' ha, lt_div_iff₀' ha] using ht

section Cooling

variable {b : ℕ × Ω → ℝ} {t : ℝ} (hb : MomentWindow (inProbability P) b 1)

local notation "s" => Cooling.share (1/2) b

include hb

omit hz in
/-- One sample approximation works both inside and outside the WBIC
window, even for data-dependent temperature choices. -/
theorem cooling (v : ℝ) :
    Tendsto (fun x => Cooling.scale (1/2) b x *
      (2 * Coexistence.empirical D Xs b (fun _ => charges v) x.1 x.2 left - 1) -
        (s x * gap A Xs x - (1 - s x) * toll D v) / 2) (inProbability P) (𝓝 0) := by
  obtain ⟨μ, hμ, hc⟩ := chart_law A hiid
  have ht := Cooling.interpolation hc hiid hb h.ahead (h.two_terms hiid he v)
  have hh : ∀ᶠ x in inProbability P,
      entry A (d₀ v) G 2 0 (fields A Xs x.1 x.2) = (D left).amplitude * gap A Xs x :=
    eventually_of_ae (.of_forall fun n => (h.coefficients hiid he v n).mono fun _ hx => hx.2)
  refine ht.congr' ?_
  filter_upwards [hh] with x hx
  rw [Cooling.move, read_vote, sub_zero, h.deficit A v, h.anchor_sum v, hx, Nat.cast_one,
    rpow_one, pow_one, pow_one]
  have ha := (D left).amplitude_pos
  field_simp

/-- An adaptive posterior decision with any tie convention. Only
the slower-cooling endpoint needs a nondegenerate gap. -/
theorem adaptive (v : ℝ) (hs : Tendsto s (inProbability P) (𝓝 t)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hn : t = 1 → ∀ᵐ z ∂ν, Z z ≠ 0) (E : ℕ → Set Ω)
    (hv : ∀ᶠ x in inProbability P,
      (1 / 2 < Coexistence.empirical D Xs b (fun _ => charges v) x.1 x.2 left → x.2 ∈ E x.1) ∧
      (x.2 ∈ E x.1 → 1 / 2 ≤ Coexistence.empirical D Xs b (fun _ => charges v) x.1 x.2 left)) :
    Tendsto (fun n => P.real (E n)) atTop (𝓝 (ν.real {z | (1-t) * toll D v < t * Z z})) := by
  obtain ⟨μ, hμ, hc⟩ := chart_law A hiid
  have ha := (D left).amplitude_pos
  have hn' : t = 1 → ∀ᵐ z ∂μ, entry A (d₀ v) G 2 0 z ≠ 0 := by
    intro ht'
    have hd := h.distribution hiid he hc hz v (measurableSet_singleton (0 : ℝ))
    have h₀ : ν (Z ⁻¹' {0}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (hn ht'))
      exact fun _ hx h' => h' hx
    have hg : μ (gain A v ⁻¹' {0}) = 0 := by
      rwa [← measureReal_eq_zero_iff, hd, measureReal_eq_zero_iff]
    refine ae_iff.mpr (measure_mono_null ?_ hg)
    intro z h'
    change gain A v z = 0
    rw [gain, not_not.mp h', zero_div]
  have he' := Cooling.threshold hc hiid hb h.ahead (h.two_terms hiid he v) hs ht hn' E
  have hw : Tendsto (fun n => P.real (E n)) atTop
      (𝓝 (μ.real {z | (1-t) * toll D v < t * gain A v z})) := by
    have h₁ := he' (by
      filter_upwards [hv] with x hx
      rw [read_vote]
      exact ⟨fun hu => hx.1 (by linarith), fun hu => by linarith [hx.2 hu]⟩)
    rw [h.deficit A v] at h₁
    have hh : {z | (1-t)^1 * ((D left).amplitude * toll D v) < t^1 * entry A (d₀ v) G 2 0 z} =
        {z | (1-t) * toll D v < t * gain A v z} := by
      ext z
      simp only [mem_ofPred_eq, pow_one, gain, ← mul_div_assoc, lt_div_iff₀ ha]
      rw [mul_assoc, mul_comm (toll D v)]
    rwa [hh] at h₁
  let S := {z : ℝ | (1-t) * toll D v < t * z}
  have hh := h.distribution hiid he hc hz v
    (show MeasurableSet S from
      measurableSet_lt measurable_const (measurable_const.mul measurable_id))
  change Tendsto _ _ (𝓝 (ν.real (Z ⁻¹' S)))
  rwa [← hh]

end Cooling

omit hz

/-- Every root in the interval is controlled by the same
quadratic statistic on the training data. -/
theorem location (v : ℝ) (hl : 0 < l) (hlr : l ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ w ∈ Icc l r, majority D Xs v x w = 0 →
      0 < gap A Xs x ∧ |w^2 - toll D v / gap A Xs x| < ε := by
  obtain ⟨μ, hμ, hc⟩ := chart_law A hiid
  have ht := (h.two_terms hiid he v).location hc hiid h.ahead hl hlr hε
  have he' : ∀ᶠ x in inProbability P,
      entry A (d₀ v) G 2 0 (fields A Xs x.1 x.2) = (D left).amplitude * gap A Xs x :=
    eventually_of_ae (.of_forall fun n => (h.coefficients hiid he v n).mono fun _ hx => hx.2)
  filter_upwards [ht, he'] with x hx hh w hw hw'
  have hs := hx w hw hw'
  have ha := (D left).amplitude_pos
  rw [h.deficit A v, hh, mul_pos_iff_of_pos_left ha, mul_div_mul_left _ _ ha.ne'] at hs
  exact hs

/-- Simultaneous expansion of twice the leader's posterior minus one,
with the same quadratic fluctuation throughout the temperature axis. -/
theorem uniform (v : ℝ) (hl : 0 < l) (hlr : l ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ w ∈ Icc l r,
      |log x.1 * majority D Xs v x w - (w^2 * gap A Xs x - toll D v) / 2| < ε := by
  obtain ⟨μ, hμ, hc⟩ := chart_law A hiid
  have e := h.two_terms hiid he v
  have ht := Mixed.Axis.uniform hc hiid h.ahead e.order
    (Nat.cast_pos.mpr e.delay) e.below hl hlr hε
  have hs := hc.fields_mem hiid ((chartCover A).closed_support μ)
    ((chartCover A).support_ae (hc.regular hiid))
  have hz : ∀ᶠ x in inProbability P,
      entry A (d₀ v) G 2 0 (fields A Xs x.1 x.2) = (D left).amplitude * gap A Xs x :=
    eventually_of_ae (.of_forall fun n => (h.coefficients hiid he v n).mono fun _ hx => hx.2)
  filter_upwards [ht, hz, eventually_of_ae (p := fun x =>
    fields A Xs x.1 x.2 ∈ (chartCover A).support μ) (.of_forall hs)] with x hx hz' hs' w hw
  have hv := hx w hw
  have ha := (D left).amplitude_pos
  rw [e.response_eq hc hiid hs', h.deficit A v, h.anchor_sum v, hz', Nat.cast_one, rpow_one,
    sub_zero, show (w^2 * ((D left).amplitude * gap A Xs x) -
      (D left).amplitude * toll D v) / (2 * (D left).amplitude) =
      (w^2 * gap A Xs x - toll D v) / 2 by field_simp] at hv
  exact hv

omit he in
/-- The third basin has vanishing mass, on the same scale as the
decision margin. The rate holds for any cooling schedule with
diverging effective sample size. -/
theorem extra_rate {b : ℕ × Ω → ℝ} (hb : MomentWindow (inProbability P) b 1) (v : ℝ) :
    Tendsto (fun x => logTime b x *
      Coexistence.empirical D Xs b (fun _ => charges v) x.1 x.2 extra)
      (inProbability P) (𝓝 (toll D v / 2)) := by
  have hp := Pricing.fixed hiid hb left (charges v) h.ahead 2
  have ht := hp.mass_scale hiid hb (by norm_num) extra (τ := 1)
    (by rw [h.delay_extra, Nat.cast_one]) (by norm_num)
  rw [h.delay_extra, Nat.cast_one, ite_eq_left rfl, ite_eq_right (by norm_num : (1:ℝ) ≠ 2),
    add_zero, h.active_eq, h.anchor_sum, show charges v extra = v by rfl,
    show exp (-v) * (D extra).amplitude / (2 * (D left).amplitude) = toll D v / 2 by
      unfold toll; ring] at ht
  simpa only [rpow_one] using ht

end Matched
end Duel
namespace Copies

/-- Two leading copies of a single model, with a lower-multiplicity
model on the first coordinate. The latter is free to share any
information with the leaders consistent with the common reference. -/
theorem matched {E : Basin q} (hr : B.reference =ᵐ[q] E.reference)
    (hl : B.lam = E.lam) (hm : B.m = E.m + 1) :
    Duel.Matched (Duel.family (first B) (second B) (first E)) := by
  have hp : ∀ᵐ x ∂q, B.p B.w₀ x = E.p E.w₀ x := by
    filter_upwards [hr, B.standing.pos, E.standing.pos] with x hx hb he
    exact log_injOn_pos (hb B.w₀ B.standing.mem) (he E.w₀ E.standing.mem) hx
  refine ⟨tied B, ?_, rfl, hl, rfl, hm⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hp] with x h₁ h₂
  exact congrArg log (congrArg₂ (· * ·) h₂ h₁)

end Copies
end Rati.SLT.Phase.Basin
