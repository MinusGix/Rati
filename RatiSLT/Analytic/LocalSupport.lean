/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Rotation

/-!
# Gaussian support seen through compact families

The topology of the chart CLT is the topology of uniform convergence.
Subleading pole coefficients are continuous on each common Lipschitz
ball. A support test in the ambient topology alone would therefore
be insufficient.

Here the balls may be any increasing compact convex family stable
under rescaling into larger members. Close sets separately on each
member. For a Gaussian carried by their union, the resulting support
is linear. If a one-observation feature has the same covariance, and
is itself carried by this union, it belongs to that support almost
surely. Separation on compact sets and a single scalar Gaussian tail
give this conclusion without moment bounds for the stronger norm.
-/

noncomputable section
namespace Rati.SLT.Phase.Rotation

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A countable family of regularity bounds. Its union may be a
proper subspace of the space in which the weak convergence holds. -/
structure Cover (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  part : ℕ → Set E
  mono : Monotone part
  zero : ∀ n, (0 : E) ∈ part n
  compact : ∀ n, IsCompact (part n)
  convex : ∀ n, Convex ℝ (part n)
  scale : ∀ n (c : ℝ), ∃ m, MapsTo (fun x => c • x) (part n) (part m)

namespace Cover

variable (C : Cover E)

def carrier := ⋃ n, C.part n

def Closed (S : Set E) : Prop := ∀ n, IsClosed (S ∩ C.part n)

theorem part_closed (n : ℕ) : IsClosed (C.part n) := (C.compact n).isClosed

theorem subset (n : ℕ) : C.part n ⊆ C.carrier := subset_iUnion C.part n

theorem carrier_closed : C.Closed C.carrier := by
  intro n
  rw [inter_eq_self_of_subset_right (C.subset n)]
  exact C.part_closed n

theorem add (n m : ℕ) : ∃ l, ∀ x ∈ C.part n, ∀ y ∈ C.part m, x + y ∈ C.part l := by
  obtain ⟨l, hl⟩ := C.scale (max n m) 2
  refine ⟨l, fun x hx y hy => ?_⟩
  have h := hl ((C.convex _) (C.mono (le_max_left _ _) hx) (C.mono (le_max_right _ _) hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  simpa only [smul_add, smul_smul, mul_one_div_cancel (by norm_num : (2:ℝ) ≠ 0),
    one_smul] using h

theorem joint (m n : ℕ) (a b : ℝ) :
    ∃ l, ∀ x ∈ C.part m, ∀ y ∈ C.part n, a • x + b • y ∈ C.part l := by
  obtain ⟨i, hi⟩ := C.scale m a
  obtain ⟨j, hj⟩ := C.scale n b
  obtain ⟨l, hl⟩ := C.add i j
  exact ⟨l, fun _ hx _ hy => hl _ (hi hx) _ (hj hy)⟩

theorem combination {x y : E} (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) (a b : ℝ) :
    a • x + b • y ∈ C.carrier := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  obtain ⟨l, hl⟩ := C.joint m n a b
  exact C.subset l (hl x hm y hn)

theorem preimage {S : Set E} (hs : C.Closed S) {f : E → E}
    (hf : Continuous f) (hm : ∀ n, ∃ m, MapsTo f (C.part n) (C.part m)) :
    C.Closed (f ⁻¹' S) := by
  intro n
  obtain ⟨m, h⟩ := hm n
  have he : f ⁻¹' S ∩ C.part n = f ⁻¹' (S ∩ C.part m) ∩ C.part n :=
    Set.ext fun _ => ⟨fun hx => ⟨⟨hx.1, h hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  rw [he]
  exact ((hs m).preimage hf).inter (C.part_closed n)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E}

/-- All constraints closed under bounded approximation, at once. -/
def support (μ : Measure E) : Set E :=
  {x | ∀ S : Set E, C.Closed S → S ∈ ae μ → x ∈ S}

omit [SecondCountableTopology E] [BorelSpace E] in
theorem closed_support (μ : Measure E) : C.Closed (C.support μ) := by
  intro n
  have he : C.support μ ∩ C.part n =
      C.part n ∩ (⋂ S : {S : Set E // C.Closed S ∧ S ∈ ae μ}, (S.val ∩ C.part n)) := by
    ext x
    constructor
    · exact fun h => ⟨h.2, mem_iInter.mpr fun S => ⟨h.1 _ S.2.1 S.2.2, h.2⟩⟩
    exact fun h => ⟨fun S hs hv => (mem_iInter.mp h.2 ⟨S, hs, hv⟩).1, h.1⟩
  rw [he]
  exact (C.part_closed _).inter (isClosed_iInter fun S => S.2.1 n)

omit [SecondCountableTopology E] [BorelSpace E] in
theorem supported (h : C.carrier ∈ ae μ) : C.support μ ⊆ C.carrier :=
  fun _ hx => hx _ C.carrier_closed h

theorem support_ae (h : C.carrier ∈ ae μ) : C.support μ ∈ ae μ := by
  have ha (n) : ∀ᵐ x ∂μ, x ∈ C.part n → x ∈ (μ.restrict (C.part n)).support :=
    (ae_restrict_iff' (C.part_closed n).measurableSet).mp Measure.support_mem_ae
  filter_upwards [h, ae_all_iff.mpr ha] with x hx hv S hs hm
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  have hh : ∀ᵐ y ∂μ.restrict (C.part n), y ∈ S ∩ C.part n :=
    (ae_restrict_of_ae hm).and (ae_restrict_mem (C.part_closed n).measurableSet)
  exact (Measure.support_subset_of_isClosed (hs n) hh (hv n hn)).1

variable [IsProbabilityMeasure μ] (h : C.carrier ∈ ae μ) (hr : Invariant μ)

include h hr

/-- Sectionwise closed constraints extend from almost every pair
of draws to every pair of support points. -/
theorem arc_mem {x y : E} (hx : x ∈ C.support μ) (hy : y ∈ C.support μ) (t : ℝ) :
    arc x y t ∈ C.support μ := by
  intro S hs hm
  have ht : ∀ᵐ z ∂μ.prod μ, arc z.1 z.2 t ∈ S := by
    apply ae_of_ae_map (f := fun z : E × E => arc z.1 z.2 t)
      (continuous_pair t).measurable.aemeasurable
    rwa [hr t]
  obtain ⟨n, hn⟩ := mem_iUnion.mp (C.supported h hy)
  apply hx ((fun z => arc z y t) ⁻¹' S)
  · apply C.preimage hs (by unfold arc; fun_prop)
    intro m
    obtain ⟨l, hl⟩ := C.joint m n (cos t) (sin t)
    exact ⟨l, fun _ hz => hl _ hz y hn⟩
  filter_upwards [Measure.ae_ae_of_ae_prod ht, h] with z hz hz'
  obtain ⟨m, hm⟩ := mem_iUnion.mp hz'
  apply hy ((fun w => arc z w t) ⁻¹' S) _ hz
  apply C.preimage hs (by unfold arc; fun_prop)
  intro n
  obtain ⟨l, hl⟩ := C.joint m n (cos t) (sin t)
  exact ⟨l, fun _ hw => hl z hm _ hw⟩

theorem support_add {x y : E} (hx : x ∈ C.support μ) (hy : y ∈ C.support μ) :
    x + y ∈ C.support μ := by
  have hp := C.arc_mem h hr hx hy (π/4)
  have he := C.arc_mem h hr hp hp (π/4)
  rw [arc, cos_pi_div_four, sin_pi_div_four, arc, cos_pi_div_four, sin_pi_div_four,
    ← add_smul, ← smul_add, smul_smul,
    show (√2/2+√2/2)*(√2/2) = 1 by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)],
    one_smul] at he
  exact he

theorem support_zero : (0:E) ∈ C.support μ := by
  obtain ⟨x, hx⟩ := (show ∀ᵐ x ∂μ, x ∈ C.support μ from C.support_ae h).exists
  have hn : -x ∈ C.support μ := by simpa [arc] using C.arc_mem h hr hx hx π
  simpa using C.support_add h hr hx hn

theorem support_smul {x : E} (hx : x ∈ C.support μ) (a : ℝ) :
    a • x ∈ C.support μ := by
  obtain ⟨n, hn⟩ := exists_nat_gt |a|
  have hp := (abs_nonneg _).trans_lt hn
  have hv : |a / n| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact hn.le
  have hc := cos_arccos (abs_le.mp hv).1 (abs_le.mp hv).2
  have he := C.arc_mem h hr hx (C.support_zero h hr) (arccos (a/n))
  rw [arc, hc, smul_zero, add_zero] at he
  have hi (j : ℕ) : (j:ℝ) • ((a/n) • x) ∈ C.support μ := by
    induction j with
    | zero => simpa using C.support_zero h hr
    | succ j ih =>
      rw [Nat.cast_succ, add_smul, one_smul]
      exact C.support_add h hr ih he
  simpa only [smul_smul, mul_div_cancel₀ _ hp.ne'] using hi n

/-- Linearity is a consequence of rotation invariance. -/
def space (h : C.carrier ∈ ae μ) (hr : Invariant μ) : Submodule ℝ E where
  carrier := C.support μ
  add_mem' := C.support_add h hr
  zero_mem' := C.support_zero h hr
  smul_mem' c _ hx := C.support_smul h hr hx c

omit h hr [SecondCountableTopology E] in
theorem tail (h : C.carrier ∈ ae μ) :
    Tendsto (fun n => μ (C.part n)ᶜ) atTop (𝓝 0) := by
  have hz : μ (⋂ n, (C.part n)ᶜ) = 0 := by
    rw [← compl_iUnion]
    exact h
  rw [← hz]
  exact tendsto_measure_iInter_atTop
    (fun i => (C.part_closed i).measurableSet.compl.nullMeasurableSet)
    (fun _ _ h => compl_subset_compl.mpr (C.mono h)) ⟨0, measure_ne_top _ _⟩

omit h hr in
private theorem upper_tail_pos : 0 < gaussianReal 0 1 (Ioi 1) := by
  by_contra! hn
  have he := gaussianReal_absolutelyContinuous' _ one_ne_zero (nonpos_iff_eq_zero.mp hn)
  exact (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a := (1:ℝ)))).ne' he

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {W : X → E} [CompleteSpace E]

omit h hr [SecondCountableTopology E] [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
  [CompleteSpace E] in
private theorem deviation (g : Matching q W μ) (L : StrongDual ℝ E) {a : ℝ} (ha : 0 < a)
    (ht : μ {z | a < L z} < gaussianReal 0 1 (Ioi 1)) : Var[L ∘ W; q] ≤ a^2 := by
  by_contra! hh
  let σ := √(Var[L ∘ W; q])
  have hs : a < σ := (lt_sqrt ha.le).mpr hh
  have hv := variance_nonneg (L ∘ W) q
  have he := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  have hn : NNReal.mk (σ^2) (sq_nonneg _) = (Var[L ∘ W; q]).toNNReal :=
    NNReal.eq ((sq_sqrt hv).trans (coe_toNNReal _ hv).symm)
  rw [mul_zero, mul_one, hn, ← g.dual L] at he
  change μ (L ⁻¹' Ioi a) < _ at ht
  rw [← Measure.map_apply L.continuous.measurable measurableSet_Ioi, ← he,
    Measure.map_apply (by fun_prop) measurableSet_Ioi] at ht
  exact ht.not_ge (measure_mono fun z hz =>
    show a < σ*z from hs.trans_le (le_mul_of_one_le_right (ha.trans hs).le hz.le))

omit hr in
/-- If a closed convex set misses the support, a matching feature
cannot hit it with positive probability. The bound on the Gaussian
side uses one fixed normal quantile for every separating direction. -/
theorem misses (g : Matching q W μ)
    {T : Set E} (ht : IsClosed T) (hc : Convex ℝ T) (hd : Disjoint (C.support μ) T) :
    q (W ⁻¹' T) = 0 := by
  have hr := g.invariant
  obtain ⟨n, hn⟩ := ((C.tail h).eventually_lt_const upper_tail_pos).exists
  suffices ∀ r : ℝ, 0 < r → q (W ⁻¹' T) ≤ ENNReal.ofReal (1/r^2) by
    have he := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_pow_atTop (n := 2) (by decide)))
    rw [ENNReal.ofReal_zero] at he
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto he
      ((eventually_gt_atTop 0).mono fun r hr => this r hr))
  intro r hr'
  obtain ⟨m, hm⟩ := C.scale n r
  have h₁ : Convex ℝ (C.support μ ∩ C.part m) :=
    (C.space h hr).convex.inter (C.convex m)
  have h₂ := (C.compact m).of_isClosed_subset (C.closed_support μ m) inter_subset_right
  obtain ⟨L, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed h₁ h₂ hc ht
    (hd.mono_left inter_subset_left)
  have hp : 0 < a := by simpa using ha 0 ⟨C.support_zero h hr, C.zero m⟩
  have hv : Var[L ∘ W; q] ≤ (a/r)^2 := by
    refine deviation g L (div_pos hp hr') ((measure_mono_ae ?_).trans_lt hn)
    filter_upwards [C.support_ae h] with z hz hz' he
    have hu := ha (r • z) ⟨C.support_smul h hr hz r, hm he⟩
    rw [map_smul, smul_eq_mul] at hu
    exact hu.not_ge ((div_lt_iff₀' hr').mp hz').le
  have hl := meas_ge_le_variance_div_sq (g.second.continuousLinearMap_comp L) hp
  have hz : ∫ x, L (W x) ∂q = 0 := by
    rw [L.integral_comp_comm (g.second.integrable (by norm_num)), g.center, map_zero]
  rw [hz] at hl
  refine le_trans (le_trans (measure_mono ?_) hl) (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    simp only [mem_ofPred_eq, sub_zero]
    exact (hab.trans (hb _ hx)).le.trans (le_abs_self _)
  refine (div_le_div_of_nonneg_right hv (sq_nonneg a)).trans_eq ?_
  field_simp

omit hr in
/-- A matching observation lies in the regular Gaussian support almost
surely. It suffices that the two laws are carried by the regular subspace.
No quantitative tail for the regularity bounds is assumed. -/
theorem feature (g : Matching q W μ) (hw : ∀ᵐ x ∂q, W x ∈ C.carrier) :
    ∀ᵐ x ∂q, W x ∈ C.support μ := by
  let ν := q.map W
  have ha (n) : ∀ᵐ z ∂ν, z ∈ C.part n → z ∈ (ν.restrict (C.part n)).support :=
    (ae_restrict_iff' (C.part_closed n).measurableSet).mp Measure.support_mem_ae
  filter_upwards [hw, ae_of_ae_map g.measurable.aemeasurable (ae_all_iff.mpr ha)] with x hx hv
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  by_contra hy
  have hu := (C.closed_support μ n).isOpen_compl.mem_nhds (x := W x)
    (fun hz => hy hz.1)
  obtain ⟨ε, he, hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  have hd : Disjoint (C.support μ) (Metric.closedBall (W x) ε ∩ C.part n) :=
    disjoint_left.mpr fun _ hz h' => hh h'.1 ⟨hz, h'.2⟩
  have hc : IsClosed (Metric.closedBall (W x) ε ∩ C.part n) :=
    Metric.isClosed_closedBall.inter (C.part_closed n)
  have hm := C.misses h g hc ((convex_closedBall _ _).inter (C.convex n)) hd
  have hp := (Measure.mem_support_iff_forall _).mp (hv n hn) _
    (Metric.closedBall_mem_nhds (W x) he)
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
    show ν = q.map W from rfl, Measure.map_apply g.measurable hc.measurableSet, hm] at hp
  exact lt_irrefl _ hp

omit h hr

section Mapping
omit [CompleteSpace E] [SecondCountableTopology E]
variable {Ω F : Type*} [MeasurableSpace Ω] [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E}

/-- The empirical fields remain in some fixed part except on a set
whose probability can be made arbitrarily small. -/
def Bounded (P : Measure Ω) (Y : ℕ → Ω → E) :=
  ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ n in atTop, P {ω | Y n ω ∉ C.part m} ≤ ENNReal.ofReal ε

/-- Portmanteau on each part. No global closedness or even
measurability of S is needed for the outer-measure inequality. -/
theorem portmanteau (ht : TendstoInDistribution Y atTop id (fun _ => P) μ)
    (hb : C.Bounded P Y) {S : Set E} (hs : C.Closed S) :
    limsup (fun n => P (Y n ⁻¹' S)) atTop ≤ μ S := by
  refine ENNReal.le_of_forall_pos_le_add fun ε he htop => ?_
  have he' : 0 < (ε : ℝ) := he
  obtain ⟨m, hm⟩ := hb _ (half_pos he')
  let δ := ENNReal.ofReal ((ε:ℝ)/2)
  have hd : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos he')
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht.tendsto (hs m)
  change limsup (fun n => P.map (Y n) (S ∩ C.part m)) atTop ≤ μ.map id (S ∩ C.part m) at hu
  rw [Measure.map_id] at hu
  have hhi : μ S < μ S + δ := by
    simpa only [add_zero] using ENNReal.add_lt_add_left htop.ne hd
  have hh := eventually_lt_of_limsup_lt ((hu.trans (measure_mono inter_subset_left)).trans_lt hhi)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hm, hh] with n hn hn'
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) (hs m).measurableSet] at hn'
  have heq : δ + δ = ε := by
    rw [← ENNReal.ofReal_add (half_pos he').le (half_pos he').le,
      add_halves, ENNReal.ofReal_coe_nnreal]
  refine (measure_mono (show Y n ⁻¹' S ⊆ (Y n ⁻¹' (S ∩ C.part m)) ∪
      {ω | Y n ω ∉ C.part m} from fun ω hw =>
        or_iff_not_imp_right.mpr fun h => ⟨hw, not_not.mp h⟩)).trans
    ((measure_union_le _ _).trans ((add_le_add hn'.le hn).trans_eq ?_))
  rw [add_assoc, heq]

theorem transfer (ht : TendstoInDistribution Y atTop id (fun _ => P) μ)
    (hb : C.Bounded P Y) {S : Set E} (hs : C.Closed S) (hy : ∀ n, ∀ᵐ ω ∂P, Y n ω ∈ S)
    (hc : ∀ n, ∀ᵐ ω ∂P, Y n ω ∈ C.carrier) :
    S ∈ ae μ := by
  have he (n : ℕ) : P (Y n ⁻¹' (S ∩ C.carrier)) = 1 := by
    exact (measure_congr (show Y n ⁻¹' (S ∩ C.carrier) =ᵐ[P] univ from
      ae_eq_univ.mpr ((hy n).and (hc n)))).trans measure_univ
  have hm := C.portmanteau ht hb (S := S ∩ C.carrier) (fun n => by
    rw [inter_assoc, inter_eq_self_of_subset_right (C.subset n)]; exact hs n)
  simp only [he, limsup_const] at hm
  have hS : MeasurableSet (S ∩ C.carrier) := by
    rw [carrier, inter_iUnion]
    exact MeasurableSet.iUnion fun n => (hs n).measurableSet
  have ha : ∀ᵐ z ∂μ, z ∈ S ∩ C.carrier := by
    rw [ae_iff]
    exact (measure_compl hS (measure_ne_top _ _)).trans
      (tsub_eq_zero_of_le (by rwa [measure_univ]))
  exact ha.mono fun _ hz => hz.1

/-- Continuity need only hold under a common regularity bound. -/
def Regular (f : E → F) := ∀ n, ContinuousOn f (C.part n)

variable {f : E → F}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
theorem closed_preimage (hf : C.Regular f) {S : Set F} (hs : IsClosed S) :
    C.Closed (f ⁻¹' S) := by
  intro n
  rw [inter_comm]
  exact (hf n).preimage_isClosed_of_isClosed (C.part_closed n) hs

open scoped Classical in
/-- A measurable representative without any assumption on f outside
the regular subspace. -/
def version (f : E → F) (z : E) := if z ∈ C.carrier then f z else f 0

omit [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace F]
    [MeasurableSpace F] [BorelSpace F] in
theorem version_eq {z : E} (hz : z ∈ C.carrier) (f : E → F) :
    C.version f z = f z := by simp [version, hz]

theorem measurable (hf : C.Regular f) : Measurable (C.version f) := by
  refine measurable_of_isClosed fun S hs => ?_
  have hc : MeasurableSet C.carrier := MeasurableSet.iUnion fun n => (C.part_closed n).measurableSet
  have hm : MeasurableSet (f ⁻¹' S ∩ C.carrier) := by
    rw [carrier, inter_iUnion]
    exact MeasurableSet.iUnion fun n => (C.closed_preimage hf hs n).measurableSet
  suffices C.version f ⁻¹' S = (f ⁻¹' S ∩ C.carrier) ∪ ((fun _ => f 0) ⁻¹' S ∩ C.carrierᶜ) by
    rw [this]
    exact hm.union ((measurable_const hs.measurableSet).inter hc.compl)
  ext z
  by_cases hz : z ∈ C.carrier <;> simp [version, hz]

theorem map (ht : TendstoInDistribution Y atTop id (fun _ => P) μ)
    (hb : C.Bounded P Y) (hc : ∀ n, ∀ᵐ ω ∂P, Y n ω ∈ C.carrier) (hf : C.Regular f) :
    TendstoInDistribution (fun n => f ∘ Y n) atTop f (fun _ => P) μ := by
  have hμ : ∀ᵐ z ∂μ, z ∈ C.carrier := C.transfer ht hb C.carrier_closed hc hc
  have ha (n) : AEMeasurable (f ∘ Y n) P :=
    ((C.measurable hf).comp_aemeasurable (ht.forall_aemeasurable n)).congr
      ((hc n).mono fun _ hz => C.version_eq hz _)
  have hg : AEMeasurable f μ :=
    (C.measurable hf).aemeasurable.congr (hμ.mono fun _ hz => C.version_eq hz _)
  refine ⟨ha, hg, tendsto_of_forall_isClosed_limsup_le' fun S hs => ?_⟩
  change limsup (fun n => P.map (f ∘ Y n) S) atTop ≤ μ.map f S
  simp only [Measure.map_apply_of_aemeasurable (ha _) hs.measurableSet,
    Measure.map_apply_of_aemeasurable hg hs.measurableSet, Set.preimage_comp]
  exact C.portmanteau ht hb (C.closed_preimage hf hs)

end Mapping

omit [CompleteSpace E] in
/-- A regular statistic analytic on rotations of regular draws either
equals its value at the origin almost surely or has a density. -/
theorem density_iff (h : C.carrier ∈ ae μ) (hr : Invariant μ)
    {f : E → ℝ} (hf : C.Regular f)
    (ha : ∀ x ∈ C.carrier, ∀ y ∈ C.carrier,
      AnalyticOnNhd ℝ (fun t => f (arc x y t)) univ) :
    μ.map f ≪ volume ↔ ¬ ∀ᵐ z ∂μ, f z = f 0 := by
  have he : C.version f =ᵐ[μ] f := by
    filter_upwards [h] with z hz using C.version_eq hz f
  rw [← Measure.map_congr he]
  constructor
  · intro hd hc
    have hs := hd (measure_singleton (f 0))
    rw [Measure.map_apply (C.measurable hf) (measurableSet_singleton _)] at hs
    have hn : ∀ᵐ z ∂μ, C.version f z ≠ f 0 := by
      simpa [ae_iff, Set.preimage] using hs
    obtain ⟨z, hz, hz'⟩ := (hn.and (he.trans hc)).exists
    exact hz hz'
  intro hn
  refine hr.density_ae (C.measurable hf) ?_ ?_
  case refine_2 =>
    rintro ⟨a, ha'⟩
    have he' : ∀ᵐ z ∂μ, f z = a := he.symm.trans ha'
    have hz : f 0 = a := C.support_zero h hr (f ⁻¹' {a})
      (C.closed_preimage hf isClosed_singleton) he'
    exact hn (he'.mono fun _ hx => hx.trans hz.symm)
  have hm : ∀ᵐ z ∂μ, z ∈ C.carrier := h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,
    Measure.quasiMeasurePreserving_snd.ae hm] with z hx hy
  have hv : (fun t => C.version f (arc z.1 z.2 t)) = (fun t => f (arc z.1 z.2 t)) :=
    funext fun t => C.version_eq (C.combination hx hy (cos t) (sin t)) _
  rw [hv]
  exact ha _ hx _ hy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {Y : ℕ → Ω → E}

open SingularLearningTheory

/-- Finite sample criterion. The constraints may involve functionals
that are discontinuous for the ambient norm. -/
theorem closed_iff (g : Matching q W μ) (hiid : IsIIDSample q Xs P)
    (ht : TendstoInDistribution Y atTop id (fun _ => P) μ)
    (hy : ∀ n ω, Y n ω = (√n)⁻¹ • ∑ j ∈ Finset.range n, W (Xs j ω))
    (hb : C.Bounded P Y) (hc : ∀ n, ∀ᵐ ω ∂P, Y n ω ∈ C.carrier)
    (hw : ∀ᵐ x ∂q, W x ∈ C.carrier)
    {S : Set E} (hs : C.Closed S) :
    (∀ᵐ z ∂μ, z ∈ S) ↔ ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ j, x j ∈ V) →
      ∀ w : Fin n → ℝ, (∑ j, w j • W (x j)) ∈ S := by
  have h := C.transfer ht hb C.carrier_closed hc hc
  constructor
  · intro hz
    refine ⟨{x | W x ∈ C.support μ}, C.feature h g hw, fun n x hx w => ?_⟩
    have hm : (∑ j, w j • W (x j)) ∈ C.space h g.invariant :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hx j)
    exact (show (∑ j, w j • W (x j)) ∈ C.support μ from hm) _ hs hz
  rintro ⟨V, hv, he⟩
  refine C.transfer ht hb hs (fun n => ?_) hc
  have hi : ∀ᵐ ω ∂P, ∀ j, Xs j ω ∈ V :=
    ae_all_iff.mpr fun j => (hiid.measurePreserving j).quasiMeasurePreserving.ae hv
  filter_upwards [hi] with ω hω
  have ht' := he n (fun j => Xs j ω) (fun j => hω j) (fun _ => (√n)⁻¹)
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun j => W (Xs j ω))] at ht'
  rwa [hy]

end Cover
end Rati.SLT.Phase.Rotation
