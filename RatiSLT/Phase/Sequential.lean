/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import SLT.Setting

/-!
# Countable evidence portfolios, uniformly over the entire data stream

For a family of nonnegative supermartingales observed through one
filtration, the initial total budget alone controls arbitrary stopping.
Almost surely the sum converges uniformly in the date. In particular
componentwise limits can be summed, even without uniform integrability
or a rate shared across models. This is the step needed to pass from
local singular experiments to a countable catalogue.
-/

noncomputable section
namespace Rati.SLT.Phase.Sequential

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory

open scoped ENNReal

variable {Ω I : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ}

/-- A nonnegative supermartingale. The initial capital need not be one. -/
structure Capital (ℱ : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) : Prop where
  nonneg : ∀ n ω, 0 ≤ M n ω
  safe : Supermartingale M ℱ P

namespace Capital

variable (h : Capital ℱ P M)
include h

theorem mean_le (n : ℕ) : (∫ ω, M n ω ∂P) ≤ ∫ ω, M 0 ω ∂P := by
  simpa only [setIntegral_univ] using h.safe.setIntegral_le (Nat.zero_le n) MeasurableSet.univ

omit [IsFiniteMeasure P] in
theorem weight {a : ℝ} (ha : 0 ≤ a) : Capital ℱ P (fun n ω => a * M n ω) :=
  ⟨fun n ω => mul_nonneg ha (h.nonneg n ω), h.safe.smul_nonneg ha⟩

theorem converges :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (fun n => M n ω) atTop (𝓝 c) := by
  have hb (n : ℕ) : eLpNorm ((-M) n) 1 P ≤ ENNReal.ofReal (∫ ω, M 0 ω ∂P) := by
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm
      (h.safe.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (h.safe.integrable n)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (h.mean_le n)
  filter_upwards [h.safe.neg.exists_ae_tendsto_of_bdd
    ((iSup_le hb).trans_lt ENNReal.ofReal_lt_top)] with ω hω
  obtain ⟨c, hc⟩ := hω
  have ht : Tendsto (fun n => M n ω) atTop (𝓝 (-c)) := by simpa using hc.neg
  exact ⟨-c, ge_of_tendsto ht (Eventually.of_forall fun n => h.nonneg n ω), ht⟩

/-- Ville's inequality, including time zero and an unbounded monitoring horizon. -/
theorem anytime {b : ℝ} (hb : 0 < b) :
    b * P.real {ω | ∃ n, b ≤ M n ω} ≤ ∫ ω, M 0 ω ∂P := by
  let H (k : ℕ) := {ω | ∃ n ≤ k, b ≤ M n ω}
  have hm : Monotone H := by
    rintro k l hkl ω ⟨n, hn, hx⟩
    exact ⟨n, hn.trans hkl, hx⟩
  have he : ⋃ k, H k = {ω | ∃ n, b ≤ M n ω} := by
    ext ω
    simp only [mem_iUnion, H, mem_ofPred_eq]
    exact ⟨fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩⟩
  have ht : Tendsto (fun k => P.real (H k)) atTop (𝓝 (P.real {ω | ∃ n, b ≤ M n ω})) := by
    rw [← he]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  refine le_of_tendsto (ht.const_mul b) (Eventually.of_forall fun k => ?_)
  let τ (ω : Ω) : WithTop ℕ := ↑(hittingBtwn M (Ici b) 0 k ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    h.safe.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hle : ∀ ω, τ ω ≤ k := by intro ω; simp [τ, hittingBtwn_le]
  have hn : stoppedValue (-M) τ = -stoppedValue M τ := rfl
  have hi := h.safe.neg.integrable_stoppedValue hτ hle
  rw [hn, integrable_neg_iff] at hi
  have hx := h.safe.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0)
    hτ (fun ω => by simp [τ]) hle
  simp only [hn, stoppedValue_const, Pi.neg_apply, integral_neg, neg_le_neg_iff] at hx
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (f := stoppedValue M τ) (Eventually.of_forall fun ω => h.nonneg _ ω) hi b).trans hx)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hb.le
  rintro ω ⟨n, hn, hx⟩
  exact stoppedValue_hittingBtwn_mem (u := M) (s := Ici b) ⟨n, ⟨Nat.zero_le n, hn⟩, hx⟩

end Capital

variable {A : I → ℕ → Ω → ℝ}

/-- Each entry includes its own weight. Integrability and summability
are needed at the initial date only. -/
structure Portfolio (ℱ : Filtration ℕ m) (P : Measure Ω) (A : I → ℕ → Ω → ℝ) : Prop where
  entry : ∀ i, Capital ℱ P (A i)
  budget : Summable (fun i => ∫ ω, A i 0 ω ∂P)

namespace Portfolio

variable (h : Portfolio ℱ P A)
include h

theorem finite (s : Finset I) : Capital ℱ P (fun n ω => ∑ i ∈ s, A i n ω) := by
  classical
  refine ⟨fun n ω => Finset.sum_nonneg fun i _ => (h.entry i).nonneg n ω, ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (martingale_const _ _ _).supermartingale
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h.entry i).safe.add ih

omit [IsFiniteMeasure P] in
theorem outside (s : Finset I) :
    Portfolio ℱ P (fun i : {i // i ∉ s} => A i) :=
  ⟨fun i => h.entry i, h.budget.subtype _⟩

variable [Countable I]

/-- The amount a data-dependent finite portfolio can exhibit, maximized
over both the date and the selected entries, has a single budget bound. -/
theorem anytime {b : ℝ} (hb : 0 < b) :
    b * P.real {ω | ∃ (s : Finset I) (n : ℕ), b ≤ ∑ i ∈ s, A i n ω} ≤
      ∑' i, ∫ ω, A i 0 ω ∂P := by
  let H (s : Finset I) := {ω | ∃ n, b ≤ ∑ i ∈ s, A i n ω}
  have hm : Monotone H := by
    rintro s t hst ω ⟨n, hn⟩
    exact ⟨n, hn.trans (Finset.sum_le_sum_of_subset_of_nonneg hst
      fun i _ _ => (h.entry i).nonneg n ω)⟩
  have he : ⋃ s, H s = {ω | ∃ (s : Finset I) (n : ℕ), b ≤ ∑ i ∈ s, A i n ω} := by
    ext ω
    simp [H]
  rw [← he]
  have ht : Tendsto (fun s => P.real (H s)) atTop (𝓝 (P.real (⋃ s, H s))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  refine le_of_tendsto_of_tendsto (ht.const_mul b) h.budget.hasSum
    (Eventually.of_forall fun s => ?_)
  have he := (h.finite s).anytime hb
  rwa [integral_finsetSum _ (fun i _ => (h.entry i).safe.integrable 0)] at he

/-- Boundedness holds for one common event of full measure. -/
theorem bounded :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ (s : Finset I) (n : ℕ), ∑ i ∈ s, A i n ω ≤ C := by
  let S := {ω | ¬∃ C : ℝ, ∀ (s : Finset I) (n : ℕ), ∑ i ∈ s, A i n ω ≤ C}
  rw [ae_iff, ← measureReal_eq_zero_iff]
  by_contra hpos
  have hp : 0 < P.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpos)
  obtain ⟨b, hb, hb'⟩ := exists_gt (max ((∑' i, ∫ ω, A i 0 ω ∂P) / P.real S) 0) |>.imp
    (fun _ hb => max_lt_iff.mp hb)
  have hs : S ⊆ {ω | ∃ (s : Finset I) (n : ℕ), b ≤ ∑ i ∈ s, A i n ω} := by
    intro ω hω
    by_contra hx
    simp only [mem_ofPred_eq, not_exists, not_le] at hx
    exact hω ⟨b, fun s n => (hx s n).le⟩
  exact ((div_lt_iff₀ hp).mp hb).not_ge
    ((mul_le_mul_of_nonneg_left (measureReal_mono hs) hb'.le).trans (h.anytime hb'))

theorem summable : ∀ᵐ ω ∂P, ∀ n, Summable fun i => A i n ω := by
  filter_upwards [h.bounded] with ω hω n
  obtain ⟨C, hC⟩ := hω
  exact summable_of_sum_le (fun i => (h.entry i).nonneg n ω) (fun s => hC s n)

private theorem small_tail {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂P, ∃ s : Finset I, ∀ (t : Finset {i // i ∉ s}) (n : ℕ),
      ∑ i ∈ t, A i n ω ≤ b := by
  let S := {ω | ¬∃ s : Finset I, ∀ (t : Finset {i // i ∉ s}) (n : ℕ),
    ∑ i ∈ t, A i n ω ≤ b}
  have hz : b * P.real S ≤ 0 := by
    refine ge_of_tendsto (tendsto_tsum_compl_atTop_zero
      (fun i => ∫ ω, A i 0 ω ∂P)) (Eventually.of_forall fun s => ?_)
    refine le_trans ?_ ((h.outside s).anytime hb)
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hb.le
    intro ω hω
    by_contra hx
    simp only [mem_ofPred_eq, not_exists, not_le] at hx
    exact hω ⟨s, fun t n => (hx t n).le⟩
  rw [ae_iff, ← measureReal_eq_zero_iff]
  exact le_antisymm (nonpos_of_mul_nonpos_right hz hb) measureReal_nonneg

/-- A finite subcatalogue, chosen once per path and tolerance, controls
the entire omitted mass at every date. -/
theorem uniform_tail :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ s : Finset I, ∀ n, ∑' i : {i // i ∉ s}, A i n ω < ε := by
  have ht := ae_all_iff.mpr fun k : ℕ => h.small_tail
    (show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity)
  filter_upwards [h.summable, ht] with ω he hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := hω k
  exact ⟨s, fun n => lt_of_le_of_lt
    (((he n).subtype (fun i => i ∉ s)).tsum_le_of_sum_le (fun t => hs t n)) hk⟩

omit h [Countable I] [IsFiniteMeasure P] in
private lemma majorize {J : Type*} {f g : J → ℝ} (hg : Summable g)
    (hf : ∀ i, |f i| ≤ g i) : |∑' i, f i| ≤ ∑' i, g i := by
  simp_rw [← Real.norm_eq_abs] at hf ⊢
  have hs := hg.of_nonneg_of_le (fun i => norm_nonneg _) hf
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hf hg)

/-- A pathwise dominated convergence principle with a *moving* majorant.
The signed payoffs can be chosen after seeing the whole path. -/
theorem dominated :
    ∀ᵐ ω ∂P, ∀ (f : I → ℕ → ℝ) (c : I → ℝ), (∀ i n, |f i n| ≤ A i n ω) →
      (∀ i, Tendsto (f i) atTop (𝓝 (c i))) →
      Summable c ∧ Tendsto (fun n => ∑' i, f i n) atTop (𝓝 (∑' i, c i)) := by
  filter_upwards [h.summable, h.uniform_tail, h.bounded] with ω he ht hω f c hf hc
  obtain ⟨C, hC⟩ := hω
  have hsum : Summable (fun i => |c i|) := by
    refine summable_of_sum_le (fun i => abs_nonneg _) (c := C) fun s => ?_
    refine le_of_tendsto (tendsto_finsetSum s fun i _ => (hc i).abs) ?_
    exact Eventually.of_forall fun n =>
      (Finset.sum_le_sum fun i _ => hf i n).trans (hC s n)
  have hsc := summable_abs_iff.mp hsum
  refine ⟨hsc, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨s, hs⟩ := ht (ε / 3) (by positivity)
  have ha (n : ℕ) : Summable (fun i => f i n) :=
    (he n).of_norm_bounded fun i => by simpa only [Real.norm_eq_abs] using hf i n
  have hb (n : ℕ) : |∑' i : {i // i ∉ s}, f i n| < ε / 3 := by
    exact lt_of_le_of_lt (majorize
      ((he n).subtype (fun i => i ∉ s)) (fun i => hf i n)) (hs n)
  have hd : |∑' i : {i // i ∉ s}, c i| ≤ ε / 3 := by
    refine (majorize (hsum.subtype (fun i => i ∉ s)) (fun _ => le_rfl)).trans ?_
    refine (hsum.subtype _).tsum_le_of_sum_le fun t => ?_
    refine le_of_tendsto (tendsto_finsetSum t fun i _ => (hc i).abs) ?_
    refine Eventually.of_forall fun n => ?_
    exact (Finset.sum_le_sum (s := t) fun i _ => hf i n).trans
      ((((he n).subtype _).sum_le_tsum t fun i _ => (h.entry i).nonneg n ω).trans (hs n).le)
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_finsetSum s fun i _ => hc i)
    (ε / 3) (by positivity)] with n hn
  rw [← (ha n).sum_add_tsum_compl (s := s), ← hsc.sum_add_tsum_compl (s := s)]
  rw [Real.dist_eq, abs_lt] at hn
  rw [Real.dist_eq]
  have hn' := abs_lt.mp (hb n)
  have hd' := abs_le.mp hd
  change |(∑ i ∈ s, f i n) + (∑' i : {i // i ∉ s}, f i n) -
    ((∑ i ∈ s, c i) + ∑' i : {i // i ∉ s}, c i)| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- In particular, a countable portfolio of vanishing likelihoods
vanishes almost surely, even with arbitrarily slow component rates. -/
theorem vanishes (h0 : ∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => A i n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑' i, A i n ω) atTop (𝓝 0) := by
  filter_upwards [h.dominated, ae_all_iff.mpr h0] with ω hd hω
  simpa only [tsum_zero] using
    (hd (fun i n => A i n ω) (fun _ => 0)
      (fun i n => (abs_of_nonneg ((h.entry i).nonneg n ω)).le) hω).2

/-- The entire countable mixture is again a test process. This covers
non-strict thresholds at which no finite truncation need attain the sum. -/
theorem total : Capital ℱ P (fun n ω => ∑' i, A i n ω) := by
  have hn (n : ℕ) (ω : Ω) : 0 ≤ ∑' i, A i n ω := tsum_nonneg fun i => (h.entry i).nonneg n ω
  have hs (n : ℕ) (s : Set Ω) : Summable (fun i => ∫ ω in s, A i n ω ∂P) := by
    refine h.budget.of_nonneg_of_le (fun i => integral_nonneg ((h.entry i).nonneg n)) ?_
    intro i
    exact (integral_mono_measure Measure.restrict_le_self
      (.of_forall ((h.entry i).nonneg n)) ((h.entry i).safe.integrable n)).trans
        ((h.entry i).mean_le n)
  have hm (n : ℕ) : StronglyMeasurable[ℱ n] (fun ω => ∑' i, A i n ω) := by
    let : MeasurableSpace Ω := ℱ n
    exact StronglyMeasurable.tsum fun i => (h.entry i).safe.stronglyMeasurable n
  have hint (n : ℕ) : Integrable (fun ω => ∑' i, A i n ω) P := by
    refine ⟨((hm n).mono (ℱ.le n)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hn n))]
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := ∑' i, ∫ ω, A i n ω ∂P))
    have ht : Summable fun i => ∫ ω, A i n ω ∂P := by simpa using hs n univ
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg ((h.entry i).nonneg n)) ht]
    simp_rw [fun i => ofReal_integral_eq_lintegral_ofReal ((h.entry i).safe.integrable n)
      (Eventually.of_forall ((h.entry i).nonneg n))]
    rw [← lintegral_tsum fun i => ((h.entry i).safe.integrable n).aemeasurable.ennreal_ofReal]
    refine lintegral_mono_ae (h.summable.mono fun ω hω => ?_)
    exact (ENNReal.ofReal_tsum_of_nonneg (fun i => (h.entry i).nonneg n ω) (hω n)).le
  refine ⟨hn, supermartingale_of_setIntegral_succ_le hm hint ?_⟩
  intro n s hms
  have he (k : ℕ) : (∫ ω in s, ∑' i, A i k ω ∂P) = ∑' i, ∫ ω in s, A i k ω ∂P := by
    symm
    refine integral_tsum_of_summable_integral_norm
      (fun i => ((h.entry i).safe.integrable k).integrableOn) ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg ((h.entry _).nonneg _ _)]
    exact hs _ _
  rw [he, he]
  exact (hs _ _).tsum_le_tsum (fun i =>
    (h.entry i).safe.setIntegral_le (Nat.le_succ n) hms) (hs _ _)

end Portfolio

section Mixing

variable {W : Type*} [mw : MeasurableSpace W] {ν : Measure W} [SFinite ν]

/-- Fubini for nonnegative test processes. The date-zero capital is allowed
to depend on the parameter. The theorem only needs finite average budget. -/
theorem integrate {Z : ℕ → Ω → W → ℝ}
    (hm : ∀ n, Measurable[(@MeasurableSpace.prod Ω W (ℱ n) mw)] (uncurry (Z n)))
    (hn : ∀ n ω w, 0 ≤ Z n ω w)
    (hc : ∀ᵐ w ∂ν, Capital ℱ P (fun n ω => Z n ω w))
    (hb : Integrable (fun w => ∫ ω, Z 0 ω w ∂P) ν) :
    Capital ℱ P (fun n ω => ∫ w, Z n ω w ∂ν) := by
  have hi (n : ℕ) : Integrable (uncurry (Z n)) (P.prod ν) := by
    have he : StronglyMeasurable (uncurry (Z n)) :=
      ((hm n).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl).stronglyMeasurable
    refine (integrable_prod_iff' he.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact hc.mono fun w h => h.safe.integrable n
    simp only [uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hn _ _ _)]
    refine hb.mono' he.integral_prod_left.aestronglyMeasurable ?_
    filter_upwards [hc] with w hw
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => hn n ω w)]
    exact hw.mean_le n
  refine ⟨fun n ω => integral_nonneg (hn n ω), supermartingale_of_setIntegral_succ_le
    (fun n => by
      let : MeasurableSpace Ω := ℱ n
      exact (hm n).stronglyMeasurable.integral_prod_right)
    (fun n => (hi n).integral_prod_left) ?_⟩
  intro n s hs
  have hr (k : ℕ) : Integrable (uncurry (Z k)) ((P.restrict s).prod ν) :=
    (hi k).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_integral_swap (hr _), integral_integral_swap (hr n)]
  exact integral_mono_ae (hr _).integral_prod_right (hr _).integral_prod_right
    (hc.mono fun _ hw => hw.safe.setIntegral_le (Nat.le_succ n) hs)

end Mixing

section Stream

variable {X : Type*} [mx : MeasurableSpace X] {q : Measure X} {Xs : ℕ → Ω → X}
  (hiid : IsIIDSample q Xs P)

/-- Exactly the first n observations. In particular date zero sees no data. -/
def past : Filtration ℕ m where
  seq n := ⨆ k ∈ {k | k < n}, MeasurableSpace.comap (Xs k) mx
  mono' := fun _ _ h => iSup_mono fun _ => iSup_mono' fun hk =>
    ⟨lt_of_lt_of_le hk h, le_rfl⟩
  le' _ := iSup_le fun k => iSup_le fun _ => (hiid.measurePreserving k).measurable.comap_le

omit [IsFiniteMeasure P] in
theorem observed {i n : ℕ} (hi : i < n) : Measurable[past hiid n] (Xs i) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le i hi le_rfl)

omit [IsFiniteMeasure P] in
theorem fresh (n : ℕ) : Indep (MeasurableSpace.comap (Xs n) mx) (past hiid n) P := by
  suffices Indep (⨆ k ∈ ({n} : Set ℕ), MeasurableSpace.comap (Xs k) mx)
      (⨆ k ∈ {k | k < n}, MeasurableSpace.comap (Xs k) mx) P by
    rwa [iSup_singleton] at this
  exact indep_iSup_of_disjoint (fun k => (hiid.measurePreserving k).measurable.comap_le)
    hiid.indep (by simp)

omit [IsFiniteMeasure P] in
theorem new_factor (n : ℕ) {r : X → ℝ} (hr : Measurable r)
    {g : Ω → ℝ} (hg : Measurable[past hiid n] g) : IndepFun g (r ∘ Xs n) P :=
  indep_of_indep_of_le (fresh hiid n).symm hg.comap_le
    (hr.comp (comap_measurable (Xs n))).comap_le

/-- Multiplicative update by one factor for each draw. -/
def product (r : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∏ k ∈ Finset.range n, r (Xs k ω)

omit [IsFiniteMeasure P] in
theorem adapted {r : X → ℝ} (hr : Measurable r) (n : ℕ) :
    Measurable[past hiid n] (product r Xs n) :=
  Finset.measurable_prod _ fun _ h => hr.comp (observed hiid (Finset.mem_range.mp h))

/-- Arbitrary observation law. A ratio can allocate probability
outside the support of the truth, hence the weak expectation bound. -/
theorem likelihood {r : X → ℝ} (hm : Measurable r) (hn : ∀ x, 0 ≤ r x)
    (hi : Integrable r q) (he : (∫ x, r x ∂q) ≤ 1) :
    Capital (past hiid) P (product r Xs) := by
  have hp (n : ℕ) (ω : Ω) : 0 ≤ product r Xs n ω := Finset.prod_nonneg fun _ _ => hn _
  have hd (n : ℕ) : Integrable (r ∘ Xs n) P :=
    (hiid.measurePreserving n).integrable_comp_of_integrable hi
  have hs (n : ℕ) : product r Xs (n + 1) = product r Xs n * (r ∘ Xs n) := by
    ext ω
    simp [product, Finset.prod_range_succ]
  have hi' (n : ℕ) : Integrable (product r Xs n) P := by
    induction n with
    | zero =>
      have h0 : product r Xs 0 = fun _ => 1 := by ext; simp [product]
      rw [h0]
      exact integrable_const _
    | succ n ih =>
      rw [hs]
      exact (new_factor hiid n hm (adapted hiid hm n)).integrable_mul ih (hd n)
  refine ⟨hp, supermartingale_of_setIntegral_succ_le
    (fun n => (adapted hiid hm n).stronglyMeasurable) hi' ?_⟩
  intro n s h
  have hs' : MeasurableSet s := (past hiid).le n _ h
  have he' : (∫ ω, (r ∘ Xs n) ω ∂P) ≤ 1 := by
    have ht := hiid.measurePreserving n
    rw [Function.comp_def, ← integral_map ht.measurable.aemeasurable
      hm.aestronglyMeasurable, ht.map_eq]
    exact he
  have hmul := new_factor hiid n hm ((adapted hiid hm n).indicator h)
  have hi : s.indicator (product r Xs n * (r ∘ Xs n)) =
      s.indicator (product r Xs n) * (r ∘ Xs n) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [hs, ← integral_indicator hs', hi,
    hmul.integral_mul_eq_mul_integral ((hi' n).indicator hs').aestronglyMeasurable
      (hd n).aestronglyMeasurable, integral_indicator hs']
  exact mul_le_of_le_one_right (integral_nonneg (hp _)) he'

/-- Evidence for an arbitrary measured family of ratios. Only the
one-step normalization condition is required almost everywhere. -/
theorem integrated_likelihood {W : Type*} [mw : MeasurableSpace W] {ν : Measure W}
    [IsFiniteMeasure ν] {r : W → X → ℝ} (hm : Measurable (uncurry r))
    (hn : ∀ w x, 0 ≤ r w x)
    (he : ∀ᵐ w ∂ν, Integrable (r w) q ∧ (∫ x, r w x ∂q) ≤ 1) :
    Capital (past hiid) P (fun n ω => ∫ w, product (r w) Xs n ω ∂ν) := by
  refine integrate (Z := fun n ω w => product (r w) Xs n ω) ?_
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => hn _ _) ?_ ?_
  · intro n
    let : MeasurableSpace Ω := past hiid n
    refine Finset.measurable_prod (f := fun k (z : Ω × W) => r z.2 (Xs k z.1))
      (Finset.range n) fun k hk => ?_
    exact hm.comp (measurable_snd.prodMk
      ((observed hiid (Finset.mem_range.mp hk)).comp measurable_fst))
  · filter_upwards [he] with w hw
    exact likelihood hiid (hm.comp (measurable_const.prodMk measurable_id))
      (hn w) hw.1 hw.2
  · simp [product]

end Stream

end Rati.SLT.Phase.Sequential
