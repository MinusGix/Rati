/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MarkedMoments
import SLT.SingularIntegrals.LocalType
import Mathlib.MeasureTheory.Measure.Support

/-!
# Genuine local basins from a resolution with prescribed centers

Consider a target set with the following property. Whenever a chart
image meets the target, its origin maps into the target. Then the
two exponents in *any* sufficiently small measurable neighborhood
are read off at the participating origins. The choice of outer
neighborhood is independent of the real powers of the marks.

The property will be enforced by resolving a nonnegative analytic
function cutting out the target. No sublevel law on the restricted
set is assumed.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.MarkedAtlas.Family

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal
open Asymptotics Metric

variable {X : Type*} [MeasurableSpace X] {q : Measure X} {B : Basin q}
  {J : Type*} [Fintype J] {u : J → (Fin B.d → ℝ) → ℝ}
  (A : Family B u) (r : J → ℝ)
  {T E : Set (Fin B.d → ℝ)}

/-- Every participating chart also meets the target at the origin. -/
def Centered (T : Set (Fin B.d → ℝ)) : Prop :=
  ∀ a, ∀ x ∈ cube B.d (A.base.b a), A.base.g a x ∈ T → A.base.g a 0 ∈ T

/-- A chart realizing the leading power and largest simultaneous
tie at that power among centers in T. -/
def Leading (T : Set (Fin B.d → ℝ)) (a : A.base.ι) : Prop :=
  A.base.g a 0 ∈ T ∧ ∀ b, A.base.g b 0 ∈ T →
    MoreSingular (A.chart r a) (A.depth r a) (A.chart r b) (A.depth r b)

theorem leading (h : ∃ a, A.base.g a 0 ∈ T) : ∃ a, A.Leading r T a := by
  classical
  let s := Finset.univ.filter fun a => A.base.g a 0 ∈ T
  obtain ⟨a,ha⟩ := h
  have hs (b) : b ∈ s ↔ A.base.g b 0 ∈ T := by simp [s]
  obtain ⟨i,hi,he⟩ := s.exists_min_image (A.chart r) ⟨a,(hs a).mpr ha⟩
  let t := s.filter fun b => A.chart r b = A.chart r i
  obtain ⟨b,hb,hb'⟩ := t.exists_max_image (A.depth r) ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hb,hc⟩ := Finset.mem_filter.mp hb
  refine ⟨b,(hs b).mp hb,fun j hj => ?_⟩
  have hj' := (hs j).mpr hj
  rw [hc]
  rcases (he j hj').lt_or_eq with h'|h'
  · exact .inl h'
  exact .inr ⟨h',hb' _ (Finset.mem_filter.mpr ⟨hj',h'.symm⟩)⟩

omit [Fintype J] in
/-- Remove the finitely many compact chart images missing the target. -/
theorem outer (hc : A.Centered T) :
    ∃ U, IsOpen U ∧ T ⊆ U ∧
      ∀ a, ∀ x ∈ cube B.d (A.base.b a), A.base.g a x ∈ U → A.base.g a 0 ∈ T := by
  let I := {a : A.base.ι // A.base.g a 0 ∉ T}
  let V (a : I) := A.base.g a.val '' cube B.d (A.base.b a.val)
  have hv (a : I) : IsClosed (V a) :=
    (isCompact_Icc.image_of_continuousOn (A.base.g_analytic a.val).continuousOn).isClosed
  refine ⟨(⋃ a, V a)ᶜ,(isClosed_iUnion_of_finite hv).isOpen_compl,?_,?_⟩
  · intro w hw h
    obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp h
    exact a.property (hc _ _ hx hw)
  intro a x hx hw
  by_contra ha
  exact hw (mem_iUnion.mpr ⟨⟨a,ha⟩,x,hx,rfl⟩)

omit [Fintype J] in
theorem inner {a : A.base.ι} (he : E ∈ 𝓝 (A.base.g a 0)) :
    ∃ b, 0 < b ∧ cube B.d b ⊆ cube B.d (A.base.b a) ∩ A.base.g a ⁻¹' E := by
  have hz : (0 : Fin B.d → ℝ) ∈ cube B.d (A.base.b a) :=
    mem_cube.mpr fun _ => ⟨le_rfl,(A.base.b_pos a).le⟩
  have h := (A.base.g_analytic a).continuousOn _ hz
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp (h.preimage_mem_nhdsWithin he)
  refine ⟨min (A.base.b a) (δ / 2),lt_min (A.base.b_pos a) (half_pos hδ),fun x hx => ?_⟩
  have hn : ‖x‖ ≤ δ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr fun j => ?_
    rw [Real.norm_of_nonneg (mem_cube.mp hx j).1]
    exact (mem_cube.mp hx j).2.trans (min_le_right _ _)
  have hs : x ∈ cube B.d (A.base.b a) := mem_cube.mpr fun j =>
    ⟨(mem_cube.mp hx j).1,(mem_cube.mp hx j).2.trans (min_le_left _ _)⟩
  refine ⟨hs,hδ' ⟨?_,hs⟩⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact hn.trans_lt (half_lt_self hδ)

theorem portion_upper (hr : 0 ≤ r) (E : Set (Fin B.d → ℝ)) (a : A.base.ι) :
    A.portion r E a =O[𝓝[>] 0] llcScale (A.chart r a) (A.depth r a) := by
  refine (IsBigO.of_norm_le ?_).trans (A.chart_law r hr a).1
  intro ε
  unfold portion mass
  rw [Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _)]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (A.finite r hr a)
    (measure_mono inter_subset_left)) (measure_mono (inter_subset_inter
      inter_subset_left (Set.Subset.refl _)))

theorem portion_lower (hr : 0 ≤ r) {a : A.base.ι} (he : E ∈ 𝓝 (A.base.g a 0)) :
    llcScale (A.chart r a) (A.depth r a) =O[𝓝[>] 0] A.portion r E a := by
  obtain ⟨b,hb,hi⟩ := A.inner he
  have h : HasLLCExponentsOn (A.measure r a) (cube B.d b) (A.base.cubeMonomial a)
      (A.chart r a) (A.depth r a) := by
    have hf : A.face r (A.chart r a) a =
        Finset.univ.filter fun j => 0 < A.base.k a j ∧ A.row r a j = A.chart r a := by
      ext j
      simp only [A.mem_face,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [depth,hf]
    exact RealCube.weighted (A.base.k a) (A.order r a) (A.order_nonneg r hr a)
      (fun _ hj => A.chart_le r hj) (A.chart_witness r a) hb
      ((A.residual_continuous r a).mono (hi.trans inter_subset_left)) (A.residual_pos r a)
  refine h.2.trans (IsBigO.of_norm_le fun ε => ?_)
  rw [Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _)]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (A.finite r hr a)
    (measure_mono (inter_subset_left.trans inter_subset_left)))
    (measure_mono (inter_subset_inter hi (Set.Subset.refl _)))

omit [Fintype J] in
theorem centered_factor {v : (Fin B.d → ℝ) → ℝ} (F : Factor A.base v) :
    A.Centered {w | v w = 0} := by
  intro a x hx h
  have hz : (0 : Fin B.d → ℝ) ∈ cube B.d (A.base.b a) :=
    mem_cube.mpr fun _ => ⟨le_rfl,(A.base.b_pos a).le⟩
  change v (A.base.g a x) = 0 at h
  rw [F.eq a x hx] at h
  obtain ⟨j,hj,hp⟩ := Finset.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp h).resolve_right (F.pos a x hx).ne')
  have ho : F.order a j ≠ 0 := by rintro he; simp [he] at hp
  change v (A.base.g a 0) = 0
  rw [F.eq a 0 hz,Finset.prod_eq_zero hj (by simp [ho]),zero_mul]

variable [IsProbabilityMeasure q]

/-- Exact local two-exponent law inside a measurable neighborhood of
the target. The lower bound needs only one participating center. -/
theorem local_law (hr : 0 ≤ r) {a : A.base.ι} (ha : A.Leading r T a)
    (hE : MeasurableSet E) (hin : E ∈ 𝓝 (A.base.g a 0))
    (hout : ∀ b, ∀ x ∈ cube B.d (A.base.b b), A.base.g b x ∈ E → A.base.g b 0 ∈ T) :
    HasLLCExponentsOn (priorMeasure (charge u r * B.φ) univ) (B.W ∩ E) B.excess
      (A.chart r a) (A.depth r a) := by
  have h : sublevelVol (priorMeasure (charge u r * B.φ) univ) (B.W ∩ E) B.excess
      =ᶠ[𝓝[>] 0] fun ε => ∑ b, A.portion r E b ε := by
    filter_upwards [Ioo_mem_nhdsGT A.base.δ_pos] with ε hε using A.decompose_on r hr hE hε.2
  refine h.trans_isTheta (isTheta_sum_of_isBigO (F := A.portion r E) a (fun b => ?_)
    (A.portion_lower r hr hin) (fun _ => Eventually.of_forall fun _ => sublevelVol_nonneg _ _ _ _))
  by_cases hb : A.base.g b 0 ∈ T
  · exact (A.portion_upper r hr E b).trans (moreSingular_iff_isBigO.mp (ha.2 b hb))
  have he : cube B.d (A.base.b b) ∩ A.base.g b ⁻¹' E = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => hb (hout _ x hx.1 hx.2)
  have hz : A.portion r E b = fun _ => 0 := by
    funext ε
    simp [portion,he,sublevelVol]
  rw [hz]
  exact isBigO_zero _ _

/-- One finite set of centers gives the type for **every** smaller
neighborhood and **every** nonnegative real exponent vector. -/
theorem neighborhoods (hc : A.Centered T) (h : ∃ a, A.base.g a 0 ∈ T) :
    ∃ U, IsOpen U ∧ T ⊆ U ∧ ∀ r, 0 ≤ r → ∃ a, A.Leading r T a ∧
      ∀ E, MeasurableSet E → (∀ w ∈ T, E ∈ 𝓝 w) → E ⊆ U →
        HasLLCExponentsOn (priorMeasure (charge u r * B.φ) univ) (B.W ∩ E) B.excess
          (A.chart r a) (A.depth r a) := by
  obtain ⟨U,ho,hi,hu⟩ := A.outer hc
  refine ⟨U,ho,hi,fun r hr => ?_⟩
  obtain ⟨a,ha⟩ := A.leading r h
  exact ⟨a,ha,fun E he hn hs =>
    A.local_law r hr ha he (hn _ ha.1) fun b x hx hw => hu b x hx (hs hw)⟩

omit [Fintype J] in
/-- Add one redundant analytic inequality before resolving. Afterwards
the original mark family alone suffices to calculate the local type. -/
theorem resolve_target [Finite J] (hu : ∀ i, Admissible (excessLoss q B.p B.w₀) B.W (u i))
    {v : (Fin B.d → ℝ) → ℝ} (hv : Admissible (excessLoss q B.p B.w₀) B.W v) :
    ∃ C : Family B u, C.Centered {w | v w = 0} := by
  let f : Option J → (Fin B.d → ℝ) → ℝ := fun i => i.elim v u
  have hf : ∀ i, Admissible (excessLoss q B.p B.w₀) B.W (f i) := by
    rintro (_|i)
    · exact hv
    exact hu i
  obtain ⟨R,hR,⟨F⟩⟩ := simultaneous B hf
  let C : Family B u := ⟨hu,R,hR,fun i => F (some i)⟩
  exact ⟨C,C.centered_factor (F none)⟩

omit [Fintype J] in
/-- Use the sum of squares of coordinate differences as target mark.
A zero germ would make the entire loss locally zero at the optimum. -/
theorem resolve_point [Finite J] (hu : ∀ i, Admissible (excessLoss q B.p B.w₀) B.W (u i))
    {x} (hk : B.excess x = 0) :
    ∃ C : Family B u, C.Centered {x} := by
  let v := fun w : Fin B.d → ℝ => ∑ j, (w j - x j) ^ 2
  have he (w) : v w = 0 ↔ w = x := by
    unfold v
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    simp [funext_iff,sub_eq_zero]
  have hv : Admissible (excessLoss q B.p B.w₀) B.W v := by
    refine ⟨fun w _ => ?_,fun w _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
    · refine Finset.analyticAt_fun_sum _ fun j _ => ?_
      have hp : AnalyticAt ℝ (fun w : Fin B.d → ℝ => w j) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin B.d => ℝ) j).analyticAt w
      exact (hp.sub analyticAt_const).fun_pow 2
    intro y hy hK hy'
    apply B.zeroSet.loss_germ y hy hK
    filter_upwards [hy'] with w hw
    rw [(he w).mp hw]
    exact hk
  have ht : {w | v w = 0} = {x} := Set.ext he
  rw [← ht]
  exact resolve_target hu hv

omit [Fintype J] in
/-- A supported zero cannot be missed by the finite family of compact
images. This works even where the prior density vanishes. -/
theorem hits {x} (hs : x ∈ (B.base.restrict B.W).support) (hk : B.excess x = 0) :
    ∃ a, ∃ y ∈ cube B.d (A.base.b a), A.base.g a y = x := by
  let S := ⋃ a, A.base.g a '' cube B.d (A.base.b a)
  have hS : IsClosed S := isClosed_iUnion_of_finite fun a =>
    (isCompact_Icc.image_of_continuousOn (A.base.g_analytic a).continuousOn).isClosed
  have hw := B.standing.compact.measurableSet
  have hf : IsClosed (B.W ∩ B.excess ⁻¹' Ici A.base.δ) :=
    B.standing.conditionI.continuousOn_K.preimage_isClosed_of_isClosed
      B.standing.compact.isClosed isClosed_Ici
  have ha : ∀ᵐ w ∂B.base.restrict B.W, w ∈ S ∪ (B.W ∩ B.excess ⁻¹' Ici A.base.δ) := by
    rw [Basin.base,priorMeasure,Measure.restrict_univ,restrict_withDensity hw,
      ae_withDensity_iff' (B.prior.continuousOn.aemeasurable hw).ennreal_ofReal]
    filter_upwards [atlas_cover A.base B.standing.compact B.prior,ae_restrict_mem hw]
      with w h h' hn
    rcases h (by intro he; simp [he] at hn) with ⟨a,y,rfl⟩|h
    · exact Or.inl (mem_iUnion.mpr ⟨a,y,y.2,rfl⟩)
    exact Or.inr ⟨h',h⟩
  rcases Measure.support_subset_of_isClosed (hS.union hf) ha hs with h|h
  · exact mem_iUnion.mp h
  exact (not_le_of_gt A.base.δ_pos (le_trans h.2 (le_of_eq hk))).elim

omit [Fintype J] in
theorem center_of_support (hc : A.Centered T) {x} (hx : x ∈ T)
    (hs : x ∈ (B.base.restrict B.W).support) (hk : B.excess x = 0) :
    ∃ a, A.base.g a 0 ∈ T := by
  obtain ⟨a,y,hy,rfl⟩ := A.hits hs hk
  exact ⟨a,hc a y hy hx⟩

/-- One positive radius works simultaneously for every nonnegative
vector of mark powers. The witness chart can vary with that vector. -/
theorem point (hu : ∀ i, Admissible (excessLoss q B.p B.w₀) B.W (u i)) {x}
    (hs : x ∈ (B.base.restrict B.W).support) (hk : B.excess x = 0) :
    ∃ C : Family B u, ∃ ρ > 0, ∀ r, 0 ≤ r → ∃ a, C.Leading r {x} a ∧
      ∀ E, MeasurableSet E → E ∈ 𝓝 x → E ⊆ closedBall x ρ →
        HasLLCExponentsOn (priorMeasure (charge u r * B.φ) univ) (B.W ∩ E) B.excess
          (C.chart r a) (C.depth r a) := by
  obtain ⟨C,hc⟩ := resolve_point hu hk
  obtain ⟨U,ho,hi,hu⟩ := C.neighborhoods hc (C.center_of_support hc rfl hs hk)
  obtain ⟨ρ,hρ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hi rfl))
  refine ⟨C,ρ,hρ,fun r hr => ?_⟩
  obtain ⟨a,ha,h⟩ := hu r hr
  exact ⟨a,ha,fun E hE hn he => h E hE (by simpa) (he.trans hb)⟩

include A in
omit [IsProbabilityMeasure q] in
theorem type_iff (hr : 0 ≤ r) {x l m} :
    HasLocalSingularityType B.excess (charge u r * B.φ) B.W x l m ↔
    HasLLCExponentsAt ((priorMeasure (charge u r * B.φ) univ).restrict B.W)
      B.excess x l m :=
  hasLocalSingularityType_iff B.standing.compact.measurableSet
    (fun _ hw => mul_nonneg (A.charge_nonneg r hw) (B.prior.nonneg hw))
    (((A.charge_continuous r hr).mul B.prior.continuousOn).aemeasurable
      B.standing.compact.measurableSet)

include A in
/-- Every supported minimizer has a local singularity type in the
sense of the vendor's local volume API. Real powers are allowed.
The local learning coefficient is strictly positive. -/
theorem local_type (hr : 0 ≤ r) {x} (hs : x ∈ (B.base.restrict B.W).support)
    (hk : B.excess x = 0) :
    ∃ l > 0, ∃ m > 0, HasLocalSingularityType B.excess (charge u r * B.φ) B.W x l m := by
  obtain ⟨C,ρ,hρ,h⟩ := point A.mark hs hk
  obtain ⟨a,_,ha⟩ := h r hr
  refine ⟨C.chart r a,C.chart_pos r hr a,C.depth r a,C.depth_pos r a,
    hasLocalSingularityType_of_forall_Ioc hρ fun δ hδ => ?_⟩
  have hm := B.standing.compact.measurableSet.inter (@measurableSet_closedBall _ _ _ _ x δ)
  refine (isSingularityType_iff hm
    (fun _ hw => mul_nonneg (C.charge_nonneg r hw.1) (B.prior.nonneg hw.1))
    ((((C.charge_continuous r hr).mul B.prior.continuousOn).mono
      inter_subset_left).aemeasurable hm)).mpr ?_
  exact ha _ measurableSet_closedBall (closedBall_mem_nhds x hδ.1)
    (closedBall_subset_closedBall hδ.2)

include A in
omit [IsProbabilityMeasure q] in
theorem finite_prior (hr : 0 ≤ r) :
    priorMeasure (charge u r * B.φ) univ B.W ≠ ∞ := by
  obtain ⟨C,hC⟩ := B.standing.compact.exists_bound_of_continuousOn
    ((A.charge_continuous r hr).mul B.prior.continuousOn)
  rw [priorMeasure,Measure.restrict_univ]
  exact withDensity_ofReal_ne_top B.standing.compact.measurableSet
    B.standing.compact.measure_lt_top.ne (C := C) fun x hx => (le_abs_self _).trans (hC x hx)

include A in
omit [IsProbabilityMeasure q] in
theorem supported (hr : 0 ≤ r) :
    (priorMeasure (charge u r * B.φ) univ).restrict B.W ≪ B.base.restrict B.W := by
  rw [← A.weighted_restrict r hr,weightedPrior,
    restrict_withDensity B.standing.compact.measurableSet]
  exact withDensity_absolutelyContinuous _ _

omit [Fintype J] [IsProbabilityMeasure q] in
/-- A local law forces positive sublevel mass in every neighborhood. -/
theorem nearby {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}
    {K : Y → ℝ} {x l t} (h : HasLLCExponentsAt μ K x l t)
    {U : Set Y} (hU : U ∈ 𝓝 x) {δ : ℝ} (hδ : 0 < δ) :
    0 < μ (U ∩ {y | K y < δ}) := by
  obtain ⟨ρ,hρ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨b,h',he⟩ := ((show ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Ioc 0 ρ from
    Ioc_mem_nhdsGT hρ).and h).exists
  obtain ⟨c,hc,_,_,hv⟩ := hasLLCExponentsOn_iff_eventually_bounds.mp he
  obtain ⟨ε,he',hp,hf⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 δ from
    Ioo_mem_nhdsGT hδ).and ((llcScale_eventually_pos (lam := l) (theta := t)).and hv)).exists
  have hm := (ENNReal.toReal_pos_iff.mp ((mul_pos hc hp).trans_le hf.1)).1
  exact hm.trans_le (measure_mono (fun y hy =>
    ⟨hb (closedBall_subset_closedBall h'.2 hy.1),lt_of_le_of_lt hy.2 he'.2⟩))

include A in
/-- Both support and minimal loss are necessary. In particular,
passing to nonnegative real powers leaves the set of points with a
local type invariant. -/
theorem marked_type_iff (hr : 0 ≤ r) {x} :
    (∃ l m, HasLocalSingularityType B.excess (charge u r * B.φ) B.W x l m) ↔
      x ∈ (B.base.restrict B.W).support ∧ B.excess x = 0 := by
  constructor
  · rintro ⟨l,m,h⟩
    have ha := (A.type_iff r hr).mp h
    have hs : x ∈ (B.base.restrict B.W).support := by
      apply (A.supported r hr).support_mono
      rw [Measure.mem_support_iff_forall]
      exact fun U hu => (nearby ha hu one_pos).trans_le (measure_mono inter_subset_left)
    have hw := B.standing.compact.measurableSet
    have hx : x ∈ B.W :=
      Measure.support_subset_of_isClosed B.standing.compact.isClosed (ae_restrict_mem hw) hs
    refine ⟨hs,le_antisymm ?_ (B.standing.rfv.excessLoss_nonneg x hx)⟩
    by_contra! hp
    have hK : ContinuousWithinAt B.excess B.W x := B.standing.conditionI.continuousOn_K x hx
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp
      (hK.preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hp)))
    have hv := nearby ha (ball_mem_nhds x hδ) (half_pos hp)
    rw [Measure.restrict_apply' hw] at hv
    apply hv.ne'
    apply measure_mono_null _ (measure_empty (μ := priorMeasure (charge u r * B.φ) univ))
    exact fun y hy => (lt_irrefl _ ((show B.excess x / 2 < B.excess y from
      hb ⟨hy.1.1,hy.2⟩).trans hy.1.2)).elim
  rintro ⟨hs,hk⟩
  obtain ⟨l,_,m,_,h⟩ := A.local_type r hr hs hk
  exact ⟨l,m,h⟩

end Rati.SLT.Phase.Basin.MarkedAtlas.Family

namespace Rati.SLT.Phase.Basin

open MeasureTheory SingularLearningTheory MarkedAtlas

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B : Basin q)

/-- Local singularity types exist exactly at supported minimizers.
The support is that of the prior on the actual parameter region.
This includes points of zero density and excludes isolated null
components allowed by the semianalytic hypotheses. -/
theorem local_type_iff (x : Fin B.d → ℝ) :
    (∃ l m, HasLocalSingularityType B.excess B.φ B.W x l m) ↔
      x ∈ (B.base.restrict B.W).support ∧ B.excess x = 0 := by
  obtain ⟨A⟩ := Family.exists_of_admissible (B := B)
    (u := fun _ : Empty => 0) (fun i => i.elim)
  have hu : Family.charge (fun _ : Empty => (0 : (Fin B.d → ℝ) → ℝ)) 0 = 1 := by
    funext w
    simp [Family.charge]
  simpa only [hu,one_mul] using A.marked_type_iff 0 le_rfl (x := x)

end Rati.SLT.Phase.Basin
