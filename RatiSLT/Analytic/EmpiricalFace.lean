/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Coexistence
import RatiSLT.Phase.PanelWidths
import Mathlib.Probability.CDF

/-!
# Observable laws of the empirical posterior in a coexistence window

Here a face consists of the basins whose leading terms balance
up to finite offsets. Each eliminated basin may be beaten by a
different opponent. The hypotheses allow adaptive temperatures,
stochastic prior offsets and arbitrary reference losses. Common
reference likelihoods give a direct special case without moments
of the reference.

The resulting criteria for each posterior readout and the entire
vector use the essential-face geometry. An actual posterior can have
random weights even if every observation in a particular coarse
channel has a deterministic limiting probability.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Coexistence

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {D : I → Basin q} {S : Set I} {β : ℝ}
  {b : ℕ × Ω → ℝ} {d : ℕ × Ω → I → ℝ} {v : I → ℝ}

/-- The sample-dependent extensive loss, the pole penalty, and the
negative log prior weight. -/
def leading (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (x : ℕ × Ω) (i : I) :=
  b x * (x.1 * (D i).fit Xs x) + (D i).penalty x.1 + d x i

/-- A coexistence window. There is no assumption on the limiting
Gibbs weights or on the empirical free energy residuals. -/
structure Window (D : I → Basin q) (Xs : ℕ → Ω → X) (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ) (S : Set I) (v : I → ℝ) : Prop where
  active : S.Nonempty
  outer : ∀ i ∉ S, ∃ j, Tendsto
    (fun x => leading D Xs b d x i - leading D Xs b d x j) (inProbability P) atTop
  inner : ∀ i ∈ S, ∀ j ∈ S, Tendsto
    (fun x => leading D Xs b d x i - leading D Xs b d x j) (inProbability P) (𝓝 (v i - v j))

variable [Fintype I] [Nonempty I]

/-- Actual posterior on the entire family, computed from empirical
free energies. -/
def empirical (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (n : ℕ) (ω : Ω) :=
  (posterior (energies D (b (n, ω)) Xs (n, ω) + d (n, ω))).prob

namespace Window

section Profiles
omit [Fintype I]
variable [Finite I]

omit [IsProbabilityMeasure q] in
/-- The leading terms can follow any profiles, up to a common
random function and finite offsets. -/
theorem profiles (p : I → Profile) (H : ℕ × Ω → ℝ)
    (he : ∀ i, Tendsto (fun x => leading D Xs b d x i - H x - (p i).score x.1)
      (inProbability P) (𝓝 (v i))) :
    Window D Xs P b d {i | Phase.Optimal p i} v where
  active := exists_optimal p
  outer i hi := by
    change ¬ Phase.Optimal p i at hi
    unfold Phase.Optimal at hi
    push Not at hi
    obtain ⟨j, hj⟩ := hi
    refine ⟨j, ?_⟩
    have ht := ((he i).sub (he j)).add_atTop (hj.gap.comp horizon)
    exact ht.congr fun x => by simp only [comp_apply]; ring
  inner i hi j hj := by
    have ht := (he i).sub (he j)
    rw [Phase.Optimal.eq_of_optimal hi hj] at ht
    exact ht.congr fun x => by ring

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem fit_agrees (hiid : IsIIDSample q Xs P) {B C : Basin q}
    (hr : B.reference =ᵐ[q] C.reference) :
    ∀ᵐ ω ∂P, ∀ n, B.fit Xs (n, ω) = C.fit Xs (n, ω) := by
  have he : ∀ᵐ ω ∂P, ∀ i, B.reference (Xs i ω) = C.reference (Xs i ω) :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae hr
  filter_upwards [he] with ω hx n
  exact congrArg (fun z : ℝ => -z / n)
    (Finset.sum_congr (s₁ := Finset.range n) rfl fun i _ => hx i)

omit [IsProbabilityMeasure q] in
/-- Choosing a log-prior schedule realizes a prescribed profile on
top of the common empirical loss. -/
theorem common (hiid : IsIIDSample q Xs P) (hr : ∀ i j, (D i).reference =ᵐ[q] (D j).reference)
    (p : I → Profile) (he : ∀ i, Tendsto
      (fun x => (D i).penalty x.1 + d x i - (p i).score x.1) (inProbability P) (𝓝 (v i))) :
    Window D Xs P b d {i | Phase.Optimal p i} v := by
  obtain ⟨j⟩ := ‹Nonempty I›
  refine profiles p (fun x => b x * (x.1 * (D j).fit Xs x)) fun i => (he i).congr' ?_
  refine eventually_of_ae (.of_forall fun n => ?_)
  filter_upwards [fit_agrees hiid (hr i j)] with ω hω
  rw [leading, hω n]
  ring

def pole (D : I → Basin q) (i : I) : Profile :=
  ⟨0, (D i).lam, (D i).m - 1⟩

omit [IsProbabilityMeasure q] in
/-- Under fixed priors and common reference likelihoods, the leading
face minimizes λ then maximizes m. -/
theorem fixed (hiid : IsIIDSample q Xs P) (hr : ∀ i j, (D i).reference =ᵐ[q] (D j).reference)
    (b : ℕ × Ω → ℝ) (v : I → ℝ) :
    Window D Xs P b (fun _ => v) {i | Phase.Optimal (pole D) i} v := by
  refine common hiid hr _ fun i => tendsto_const_nhds.congr ?_
  intro x
  simp only [pole, Profile.score, penalty]
  ring

omit [IsProbabilityMeasure q] in
/-- At the exact sample-size dependent log-prior correction the entire
family survives, even with different learning coefficients. -/
theorem balanced (hiid : IsIIDSample q Xs P)
    (hr : ∀ i j, (D i).reference =ᵐ[q] (D j).reference)
    (b : ℕ × Ω → ℝ) (v : I → ℝ) :
    Window D Xs P b (fun x i => v i - (D i).penalty x.1) univ v := by
  let p : I → Profile := fun _ => ⟨0, 0, 0⟩
  have he : {i | Phase.Optimal p i} = univ :=
    eq_univ_of_forall fun _ _ => Profile.not_ahead_self _
  rw [← he]
  refine common hiid hr _ fun i => tendsto_const_nhds.congr ?_
  intro x
  simp only [Profile.score, p]
  ring

end Profiles

variable (w : Window D Xs P b d S v) (hiid : IsIIDSample q Xs P)
  (hp : 0 < β) (hb : Tendsto b (inProbability P) (𝓝 β))
  (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
  (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)

include hiid hm hd in
omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem measurable (n : ℕ) : AEMeasurable (empirical D Xs b d n) P := by
  have hx (i : I) : AEMeasurable
      (fun ω => (energies D (b (n, ω)) Xs (n, ω) + d (n, ω)) i) P :=
    (adaptive_energy_measurable (D i).standing.measurable (D i).prior_integrable
      hiid (hm n) n).add (hd i n)
  refine AEMeasurable.of_eval fun i => ?_
  simp only [empirical, posterior_apply]
  exact (hx i).neg.exp.div (Finset.aemeasurable_fun_sum _ fun j _ => (hx j).neg.exp)

include w hiid hp hb hm

theorem track (A : ∀ i, (D i).Atlas) :
    Tendsto (fun x : ℕ × Ω => empirical D Xs b d x.1 x.2 -
      split A S β v (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  refine Gibbs.posterior_tracks (u := fun x => energies D (b x) Xs x + d x)
    (v := fun x => score A β v (fields A Xs x.1 x.2)) w.active ?_ ?_
  · intro i hi
    obtain ⟨j, hj⟩ := w.outer i hi
    have ht (k : I) := ((D k).concaveRemainder hiid).eval_tight hp hb
    refine ⟨j, (((ht i).sub (ht j)).add_atTop hj).congr fun x => ?_⟩
    simp only [Pi.add_apply, leading, energies, energy_eq]
    ring
  intro i hi j hj
  have he (k : I) := (A k).terminal_error hiid hp hm hb
  have ht := ((w.inner i hi j hj).sub_const (v i - v j)).add ((he i).sub (he j))
  rw [sub_self, sub_zero, add_zero] at ht
  refine ht.congr fun x => ?_
  simp only [score, energies, energy_eq, fields, Pi.add_apply, leading]
  ring

variable {A : ∀ i, (D i).Atlas} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ)
include h hd

theorem posterior_law :
    TendstoInDistribution (empirical D Xs b d) atTop (split A S β v) (fun _ => P) μ := by
  have ht := h.limit.continuous_comp (continuous_split A v w.active hp)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    (tendsto_inProbability_iff.mp (w.track hiid hp hb hm A)) (measurable hiid hm hd)

theorem report_law (u : I → ℝ) :
    TendstoInDistribution (fun n ω => read u (empirical D Xs b d n ω)) atTop
      (report A S β v u) (fun _ => P) μ := by
  have ht := (w.posterior_law hiid hp hb hm hd h).continuous_comp (continuous_read u)
  exact ht

theorem constant_iff (u : I → ℝ) (a : ℝ) :
    Tendsto (fun x : ℕ × Ω => read u (empirical D Xs b d x.1 x.2)) (inProbability P) (𝓝 a) ↔
      Invariant A S β v u ∧ a = center D S β v u := by
  rw [Blocks.deterministic (w.report_law hiid hp hb hm hd h u),
    h.deterministic_iff (continuous_report A v u w.active hp) a,
    report_iff v u h hiid w.active hp, report_zero A v u S hp]

theorem vector_iff (p : I → ℝ) :
    Tendsto (fun x : ℕ × Ω => empirical D Xs b d x.1 x.2) (inProbability P) (𝓝 p) ↔
      (∀ i ∈ S, ∀ j ∈ S, ChartLaw.EqualMoments A i j) ∧ p = split A S β v 0 := by
  rw [Blocks.deterministic (w.posterior_law hiid hp hb hm hd h),
    ← split_iff v h hiid w.active hp]
  have hc := continuous_split A v w.active hp
  constructor
  · intro he
    have hz : (0 : ChartSpace A) ∈ μ.support :=
      (h.matching.support_iff _).mpr fun L _ => map_zero L
    have hp' : split A S β v 0 = p := Measure.support_subset_of_isClosed
      (t := {z | split A S β v z = p}) (isClosed_eq hc continuous_const) he hz
    exact ⟨hp'.symm ▸ he, hp'.symm⟩
  rintro ⟨he, rfl⟩
  exact he

end Window

section Distribution

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

theorem continuous_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ t, ν {t} = 0) : Continuous (cdf ν) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim, (cdf ν).rightLim_eq]
  have he := (cdf ν).measure_singleton t
  rw [measure_cdf, h, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at he
  exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) he

theorem cdf_reaches {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ t, ν {t} = 0) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : ∃ r, cdf ν r = a := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds ha.1)).exists
  obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds ha.2)).exists
  exact intermediate_value_univ x y (continuous_cdf h) ⟨hx.le, hy.le⟩

/-- Uniform over every cutoff, including varying, unbounded and
oscillating choices. Only the limiting law must have no atoms. -/
theorem uniform_cdf {U : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (ht : TendstoInDistribution U atTop Z (fun _ => P) Q)
    (h : ∀ t, Q.map Z {t} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, |P.real {ω | U n ω ≤ t} - cdf (Q.map Z) t| < ε := by
  have hm (n) : IsProbabilityMeasure (P.map (U n)) :=
    (Measure.isProbabilityMeasure_map_iff (ht.forall_aemeasurable n)).mpr inferInstance
  have hz : IsProbabilityMeasure (Q.map Z) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable_limit).mpr inferInstance
  have he (n : ℕ) (t : ℝ) : P.real {ω | U n ω ≤ t} = cdf (P.map (U n)) t := by
    rw [cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) measurableSet_Iic]
    rfl
  simp only [he]
  refine Panel.uniform_of_crossings (X := fun n => cdf (P.map (U n)))
    (Y := fun _ => cdf (Q.map Z)) (fun _ => monotone_cdf _)
    (.of_forall fun _ => monotone_cdf _)
    (fun _ _ => ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (.of_forall fun _ _ => ⟨cdf_nonneg _ _, cdf_le_one _ _⟩) ?_ hε
  intro a ha
  obtain ⟨r, hr⟩ := cdf_reaches h ha
  refine ⟨fun _ => r, ?_, hr ▸ tendsto_const_nhds⟩
  have hu := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto
    (E := Iic r) (by rw [frontier_Iic]; exact h _)
  change Tendsto (fun n => P.map (U n) (Iic r)) atTop (𝓝 (Q.map Z (Iic r))) at hu
  rw [← hr]
  simp only [cdf_eq_real, measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu

end Distribution

namespace Window
variable {A : ∀ i, (D i).Atlas} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (w : Window D Xs P b d S v) (hiid : IsIIDSample q Xs P)
  (hp : 0 < β) (hb : Tendsto b (inProbability P) (𝓝 β))
  (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
  (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)
  (h : ChartLaw A Xs P μ) {u : I → ℝ} (hn : ¬ Invariant A S β v u)

include w hiid hp h hn

omit [Nonempty I] in
/-- The cutoff law determined by the essential faces. -/
theorem atomless (t : ℝ) : μ.map (report A S β v u) {t} = 0 :=
  (report_density v u h hiid w.active hp).mpr hn (measure_singleton t)

include hb hm hd

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, |P.real {ω | read u (empirical D Xs b d n ω) ≤ t} -
      cdf (μ.map (report A S β v u)) t| < ε :=
  uniform_cdf (w.report_law hiid hp hb hm hd h u) (w.atomless hiid hp h hn) hε

omit hb hm hd [Nonempty I] in
theorem strict {a c : ℝ} (hac : a < c)
    (ha : 0 < cdf (μ.map (report A S β v u)) a)
    (hc : cdf (μ.map (report A S β v u)) c < 1) :
    cdf (μ.map (report A S β v u)) a < cdf (μ.map (report A S β v u)) c := by
  let g := report A S β v u
  have hg : Measurable g := (continuous_report A v u w.active hp).measurable
  have hm' : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  obtain ⟨x, hx, hxa⟩ : ∃ x ∈ μ.support, g x < a := by
    by_contra! he
    have ht : μ.map g (Iic a) = 0 := by
      rw [← w.atomless hiid hp h hn a]
      rw [Measure.map_apply hg measurableSet_Iic, Measure.map_apply hg (measurableSet_singleton _)]
      refine measure_congr ?_
      filter_upwards [Measure.support_mem_ae] with x hx
      exact (show g x ≤ a ↔ g x = a from
        ⟨fun hl => le_antisymm hl (he x hx), fun ht => ht.le⟩)
    rw [cdf_eq_real, measureReal_def, ht, ENNReal.toReal_zero] at ha
    exact (lt_irrefl _ ha)
  obtain ⟨y, hy, hcy⟩ : ∃ y ∈ μ.support, c < g y := by
    by_contra! he
    have ht : μ.map g (Iic c) = 1 := by
      rw [Measure.map_apply hg measurableSet_Iic, ← measure_univ (μ := μ)]
      refine measure_congr ?_
      filter_upwards [Measure.support_mem_ae] with y hy
      exact ⟨fun _ => trivial, fun _ => he y hy⟩
    rw [cdf_eq_real, measureReal_def, ht, ENNReal.toReal_one] at hc
    exact (lt_irrefl _ hc)
  have hd' := interior_density v u h w.active hp hx hy hxa hcy
  by_contra! he
  have hz := (cdf (μ.map g)).measure_Ioc a c
  rw [measure_cdf, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr he)] at hz
  have hv := hd' hz
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Icc_self,
    Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hv
  exact hac.not_ge hv

/-- Every nontrivial target probability has a unique cutoff.
An arbitrary sequence of thresholds attains that target asymptotically
exactly when it converges to the cutoff. -/
theorem quantile {p : ℝ} (hp' : p ∈ Ioo (0 : ℝ) 1) :
    ∃! t, cdf (μ.map (report A S β v u)) t = p ∧
      ∀ s : ℕ → ℝ, Tendsto
        (fun n => P.real {ω | read u (empirical D Xs b d n ω) ≤ s n}) atTop (𝓝 p) ↔
        Tendsto s atTop (𝓝 t) := by
  let ν := μ.map (report A S β v u)
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (continuous_report A v u w.active hp).measurable.aemeasurable).mpr inferInstance
  have hzero := w.atomless hiid hp h hn
  obtain ⟨t, ht⟩ := cdf_reaches (ν := ν) hzero hp'
  have hl {y : ℝ} (hy : y < t) : cdf ν y < p := by
    by_cases h0 : 0 < cdf ν y
    · exact (w.strict hiid hp h hn hy h0 (ht ▸ hp'.2)).trans_eq ht
    exact lt_of_le_of_lt (le_of_not_gt h0) hp'.1
  have hu {y : ℝ} (hy : t < y) : p < cdf ν y := by
    by_cases h1 : cdf ν y < 1
    · exact ht.symm.trans_lt (w.strict hiid hp h hn hy (ht ▸ hp'.1) h1)
    exact lt_of_lt_of_le hp'.2 (le_of_not_gt h1)
  refine ⟨t, ⟨ht, fun s => ?_⟩, ?_⟩
  · let C (n : ℕ) := P.real {ω | read u (empirical D Xs b d n ω) ≤ s n}
    have he : Tendsto (fun n => C n - cdf ν (s n)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [w.uniform hiid hp hb hm hd h hn hε] with n hne
      rw [Real.dist_eq, sub_zero]
      exact hne _
    constructor
    · intro ht'
      have hs : Tendsto (fun n => cdf ν (s n)) atTop (𝓝 p) := by
        simpa only [C, sub_zero, sub_sub_cancel] using ht'.sub he
      refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
      · filter_upwards [hs.eventually (lt_mem_nhds (hl hy))] with n hn'
        exact (monotone_cdf ν).reflect_lt hn'
      filter_upwards [hs.eventually (gt_mem_nhds (hu hy))] with n hn'
      exact (monotone_cdf ν).reflect_lt hn'
    intro hs
    have ht' := he.add (((continuous_cdf (ν := ν) hzero).tendsto t).comp hs)
    simpa only [comp_apply, sub_add_cancel, zero_add, ht] using ht'
  rintro y ⟨hy, -⟩
  exact le_antisymm (le_of_not_gt fun he => (hu he).ne' hy)
    (le_of_not_gt fun he => (hl he).ne hy)

end Window
end Rati.SLT.Phase.Basin.Coexistence
