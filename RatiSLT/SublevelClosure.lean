/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Sublevel
import Mathlib.MeasureTheory.Measure.Support

/-!
# Closure and local obstructions for the sublevel ideals

For each budget, remove all neighborhoods with a finite bill.
The remaining compact set is exactly where every affordable
continuous observable must vanish. Vanishing there is sufficient
for uniform approximation by affordable continuous observables.
A scalar cutoff proves this in the ambient function space, even
if that space is noncompact.

No resolution, power law or smoothness of the loss is used in
the closure theorem. The compact region can live in any Hausdorff
space with measurable open sets.
-/

noncomputable section
namespace Rati.SLT.Sublevel.Region

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
  [OpensMeasurableSpace X] {μ : Measure X} {S E : Set X} {K : X → ℝ}
  (R : Region μ S K) {s t : ℝ}

/-- The places where no neighborhood passes the unweighted budget. -/
def forbidden (_R : Region μ S K) (s t : ℝ) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ¬ Bounded μ (S ∩ U) K s t}

omit [T2Space X] [OpensMeasurableSpace X] in
theorem outside {x} :
    x ∉ R.forbidden s t ↔ ∃ U ∈ 𝓝 x, Bounded μ (S ∩ U) K s t := by
  simp [forbidden]

omit [T2Space X] [OpensMeasurableSpace X] in
theorem closed_forbidden (s t : ℝ) : IsClosed (R.forbidden s t) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hu,hb⟩ := R.outside.mp hx
  refine mem_of_superset (interior_mem_nhds.mpr hu) ?_
  exact fun _ h => R.outside.mpr ⟨U,mem_interior_iff_mem_nhds.mp h,hb⟩

omit [OpensMeasurableSpace X] in
theorem forbidden_subset (s t : ℝ) : R.forbidden s t ⊆ S := by
  intro x hx
  by_contra hn
  apply hx Sᶜ (R.compact.isClosed.isOpen_compl.mem_nhds hn)
  exact ⟨0,fun _ => by simp [bill,sublevelVol]⟩

omit [OpensMeasurableSpace X] in
theorem compact_forbidden (s t : ℝ) : IsCompact (R.forbidden s t) :=
  R.compact.of_isClosed_subset (R.closed_forbidden s t) (R.forbidden_subset s t)

omit [T2Space X] [OpensMeasurableSpace X] in
/-- On compact sets local budget bounds glue with no uniformity
assumption on the local constants. -/
theorem compact_bill (he : IsCompact E) (hd : Disjoint E (R.forbidden s t)) :
    Bounded μ (S ∩ E) K s t := by
  have h (x) (hx : x ∈ E) := R.outside.mp (disjoint_left.mp hd hx)
  choose U hu hU using h
  obtain ⟨a,ha⟩ := he.elim_nhds_subcover' U hu
  let V (x : E) := S ∩ U x x.2
  have hp (x : E) : Bounded μ (V x) K s t := hU x x.2
  choose C hC using hp
  refine ⟨∑ x ∈ a, C x,fun N => ?_⟩
  refine le_trans ?_ (Finset.sum_le_sum (s := a) fun x _ => hC x N)
  unfold bill
  rw [Finset.sum_comm (s := a)]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _ _)
  let F := {w | K w ≤ radius n}
  have hi : S ∩ E ∩ F ⊆ ⋃ x ∈ a, V x ∩ F := by
    intro w hw
    obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (ha hw.1.2)
    exact mem_iUnion₂.mpr ⟨x,hx,⟨hw.1.1,hx'⟩,hw.2⟩
  have hfin : μ (⋃ x ∈ a, V x ∩ F) ≠ ∞ := by
    refine measure_ne_top_of_subset ?_ R.finite
    exact iUnion₂_subset fun _ _ => inter_subset_left.trans inter_subset_left
  exact (measureReal_mono hi hfin).trans (measureReal_biUnion_finset_le a fun i => V i ∩ F)

include R in
omit [T2Space X] [OpensMeasurableSpace X] in
theorem bounded_subset (hb : Bounded μ (S ∩ E) K s t) {U : Set X} (hu : U ⊆ E) :
    Bounded μ (S ∩ U) K s t := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,fun N => le_trans ?_ (hC N)⟩
  exact Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (sublevelVol_mono_set (inter_subset_inter_right _ hu)
      (measure_ne_top_of_subset inter_subset_left R.finite) _ _) (weight_nonneg _ _ _)

include R in
/-- A nonzero value costs a whole neighborhood of unweighted tests.
This implication uses only continuity and the cost budget. -/
theorem finite_near {f : C(X, ℝ)} (hf : f ∈ R.ideal s t) {x} (hx : f x ≠ 0) :
    ∃ U ∈ 𝓝 x, Bounded μ (S ∩ U) K s t := by
  let c := f x ^ 2 / 2
  have hc : 0 < c := half_pos (sq_pos_of_ne_zero hx)
  let U := {y | c < square f y}
  have ho : IsOpen U := isOpen_lt continuous_const (f.continuous.pow 2)
  obtain ⟨C,hC⟩ := (R.mem_iff f).mp hf
  refine ⟨U,ho.mem_nhds (half_lt_self (sq_pos_of_ne_zero hx)),C / c,fun N => ?_⟩
  rw [le_div_iff₀ hc,bill,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (hC N)
  intro n _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _ _)
  let F := {z | K z ≤ radius n}
  let H := S ∩ U ∩ F
  have hm : MeasurableSet H := (R.compact.measurableSet.inter ho.measurableSet).inter
    (measurableSet_le R.measurable measurable_const)
  have hfin : μ H ≠ ∞ := measure_ne_top_of_subset
    (inter_subset_left.trans inter_subset_left) R.finite
  have hi : H ⊆ S ∩ F := inter_subset_inter inter_subset_left (Set.Subset.refl _)
  have h' : μ.real H * c ≤ (weightedPrior μ (square f)).real H := by
    rw [mul_comm,measureReal_def,measureReal_def,← ENNReal.toReal_ofReal hc.le,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (measure_ne_top_of_subset (hi.trans inter_subset_left)
      (R.finite_square f)) ?_
    rw [weightedPrior,withDensity_apply _ hm,← setLIntegral_const]
    exact setLIntegral_mono' hm fun _ h => ENNReal.ofReal_le_ofReal
      (le_of_lt (show c < _ from h.1.2))
  exact h'.trans (measureReal_mono hi (measure_ne_top_of_subset inter_subset_left
    (R.finite_square f)))

/-- Every member of the ideal vanishes at every local obstruction. -/
theorem zero_on {f : C(X, ℝ)} (hf : f ∈ R.ideal s t) :
    ∀ x ∈ R.forbidden s t, f x = 0 := by
  intro x hx
  by_contra hn
  exact R.outside.mpr (R.finite_near hf hn) hx

/-- A single finite budget on the part of the region carrying the
observable suffices. Neither the observable nor the ambient space
needs a global uniform bound. -/
theorem of_supported (he : MeasurableSet E) (hb : Bounded μ (S ∩ E) K s t)
    {f : C(X, ℝ)} (hs : ∀ x ∈ S, x ∉ E → f x = 0) : f ∈ R.ideal s t := by
  obtain ⟨C,hC⟩ := R.compact.exists_bound_of_continuousOn f.continuous.continuousOn
  obtain ⟨D,hD⟩ := hb
  rw [R.mem_iff]
  refine ⟨C ^ 2 * D,fun N => le_trans ?_ (mul_le_mul_of_nonneg_left (hD N) (sq_nonneg _))⟩
  rw [bill,bill,Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [mul_left_comm (C^2)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _ _)
  let F := {x | K x ≤ radius n}
  have hm : MeasurableSet (S ∩ F) := R.compact.measurableSet.inter
    (measurableSet_le R.measurable measurable_const)
  rw [sublevelVol,sublevelVol,← ENNReal.toReal_ofReal (sq_nonneg C),← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top_of_subset (inter_subset_left.trans inter_subset_left) R.finite)) ?_
  rw [weightedPrior,withDensity_apply _ hm,inter_comm S E,inter_assoc,
    ← setLIntegral_const,← setLIntegral_indicator he]
  refine setLIntegral_mono' hm fun x hx => ?_
  by_cases hx' : x ∈ E
  · rw [indicator_of_mem hx']
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr ((hC _ hx.1).trans (le_abs_self _)))
  simp [hx',square,hs x hx.1 hx']

/-- Soft threshold at amplitude a. -/
def shrink (f : C(X, ℝ)) (a : ℝ) : C(X, ℝ) :=
  ⟨fun x => f x - max (-a) (min (f x) a),by fun_prop⟩

omit [MeasurableSpace X] [T2Space X] [OpensMeasurableSpace X] in
theorem shrink_zero (f : C(X, ℝ)) {a : ℝ} {x : X} (h : |f x| ≤ a) :
    shrink f a x = 0 := by
  simp [shrink,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

omit [MeasurableSpace X] [T2Space X] [OpensMeasurableSpace X] in
theorem shrink_error (f : C(X, ℝ)) {a : ℝ} (ha : 0 ≤ a) (x : X) :
    dist (f x) (shrink f a x) ≤ a := by
  rw [Real.dist_eq,show shrink f a x = f x - max (-a) (min (f x) a) from rfl,
    sub_sub_cancel]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem shrink_mem {f : C(X, ℝ)} (h : ∀ x ∈ R.forbidden s t, f x = 0)
    {a : ℝ} (ha : 0 < a) : shrink f a ∈ R.ideal s t := by
  let E := S ∩ {x | a ≤ |f x|}
  have he : IsCompact E := R.compact.inter_right (isClosed_le continuous_const f.continuous.abs)
  have hd : Disjoint E (R.forbidden s t) := disjoint_left.mpr fun x hx hf =>
    ha.not_ge (by simpa [h x hf] using (show a ≤ |f x| from hx.2))
  exact R.of_supported he.measurableSet (R.compact_bill he hd)
    fun x hx hn => shrink_zero _ (le_of_not_ge fun h' => hn ⟨hx,h'⟩)

omit [MeasurableSpace X] [T2Space X] [OpensMeasurableSpace X] in
theorem shrink_limit (f : C(X, ℝ)) :
    TendstoUniformly (fun a x => shrink f a x) f (𝓝[>] (0 : ℝ)) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with a ha x using (shrink_error f ha.1.le x).trans_lt ha.2

/-- Exact compact-open closure in the ambient function space. The
approximants actually converge uniformly on the entire space. -/
theorem closure_iff (f : C(X, ℝ)) :
    f ∈ closure (R.ideal s t : Set C(X, ℝ)) ↔ ∀ x ∈ R.forbidden s t, f x = 0 := by
  constructor
  · intro hf x hx
    have hc : IsClosed {g : C(X, ℝ) | g x = 0} :=
      isClosed_eq (continuous_eval_const _) continuous_const
    exact (hc.closure_subset_iff.mpr (show (R.ideal s t : Set C(X, ℝ)) ⊆ _ from
      fun _ h => R.zero_on h x hx)) hf
  intro h
  have ht : Tendsto (shrink f) (𝓝[>] (0 : ℝ)) (𝓝 f) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly (shrink_limit f).tendstoLocallyUniformly
  exact mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ ha =>
    R.shrink_mem h ha)

/-- The same result stated for the closed ideal. -/
theorem ideal_closure [LocallyCompactSpace X] (f : C(X, ℝ)) :
    f ∈ (R.ideal s t).closure ↔ ∀ x ∈ R.forbidden s t, f x = 0 :=
  R.closure_iff f

include R in
/-- The local obstruction sees precisely the budgets on restricted
priors. There is no measurability assumption on the cutting set. -/
theorem restrict_iff :
    Bounded μ (S ∩ E) K s t ↔ Bounded (μ.restrict S) E K s t := by
  have h : sublevelVol μ (S ∩ E) K = sublevelVol (μ.restrict S) E K := by
    funext ε
    rw [sublevelVol,sublevelVol,Measure.restrict_apply' R.compact.measurableSet,
      inter_comm _ S,inter_assoc]
  simp only [Bounded,bill,h]

/-- A local obstruction requires support, even at a zero of K. -/
theorem forbidden_support (s t : ℝ) : R.forbidden s t ⊆ (μ.restrict S).support := by
  intro x hx
  by_contra hn
  obtain ⟨U,hu,h⟩ := Measure.notMem_support_iff_exists.mp hn
  apply hx U hu
  rw [R.restrict_iff]
  exact ⟨0,fun N => by simp [bill,sublevelVol,
    show ∀ E, μ.restrict S (U ∩ E) = 0 from fun _ => measure_mono_null inter_subset_left h]⟩

omit [OpensMeasurableSpace X] in
theorem forbidden_zero (hK : ContinuousOn K S) (hn : ∀ x ∈ S, 0 ≤ K x)
    {x} (hx : x ∈ R.forbidden s t) : K x = 0 := by
  have hs := R.forbidden_subset s t hx
  refine le_antisymm ?_ (hn x hs)
  by_contra! hp
  have hh : {w | K x / 2 < K w} ∈ 𝓝[S] x :=
    (hK x hs).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hp))
  obtain ⟨U,hu,hh'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hh
  apply hx U hu
  rw [bounded_iff]
  refine summable_zero.congr_atTop ?_
  have h := (tendsto_nhdsWithin_iff.mp radius_limit).1.eventually (gt_mem_nhds (half_pos hp))
  filter_upwards [h] with n hn'
  have he : S ∩ U ∩ {w | K w ≤ radius n} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    exact ((show K x / 2 < K y from hh' ⟨hy.1.2,hy.1.1⟩).trans_le hy.2).not_ge hn'.le
  simp [sublevelVol,he]

section Local

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {ν : Measure Y} {W : Set Y} {L : Y → ℝ} (D : Region ν W L)

/-- Exact threshold from the local learning coefficient and the
logarithmic exponent. Both exponents can be real. -/
theorem forbidden_iff {x l m} (h : HasLLCExponentsAt (ν.restrict W) L x l m) :
    x ∈ D.forbidden s t ↔ l < s ∨ l = s ∧ t ≤ m := by
  constructor
  · intro hx
    obtain ⟨δ,hd,hδ⟩ := (h.and eventually_mem_nhdsWithin).exists
    have hf := hx (Metric.closedBall x δ) (Metric.closedBall_mem_nhds x hδ)
    rw [D.restrict_iff,threshold hd] at hf
    rcases lt_trichotomy l s with hl|hl|hl
    · exact .inl hl
    · exact .inr ⟨hl,le_of_not_gt fun ht => hf (.inr ⟨hl.symm,ht⟩)⟩
    exact (hf (.inl hl)).elim
  intro hc U hu hb
  obtain ⟨ρ,hρ,hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨δ,hd,hδ⟩ := (h.and (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 ρ from
    Ioc_mem_nhdsGT hρ)).exists
  have hf := D.bounded_subset hb ((Metric.closedBall_subset_closedBall hδ.2).trans hb')
  rw [D.restrict_iff,threshold hd] at hf
  rcases hc with hc|⟨hc,ht⟩ <;> rcases hf with hf|⟨hf,hm⟩ <;> linarith

/-- Closure from the entire family of local laws. -/
theorem local_closure (hL : ContinuousOn L W) (hn : ∀ x ∈ W, 0 ≤ L x)
    (he : ∀ x ∈ (ν.restrict W).support, L x = 0 →
      ∃ l m, HasLLCExponentsAt (ν.restrict W) L x l m) (f : C(Y, ℝ)) :
    f ∈ closure (D.ideal s t : Set C(Y, ℝ)) ↔
      ∀ x l m, HasLLCExponentsAt (ν.restrict W) L x l m →
        l < s ∨ l = s ∧ t ≤ m → f x = 0 := by
  rw [D.closure_iff]
  refine ⟨fun h x _ _ hl hc => h x ((D.forbidden_iff hl).mpr hc),fun h x hx => ?_⟩
  obtain ⟨l,m,hl⟩ := he x (D.forbidden_support _ _ hx) (D.forbidden_zero hL hn hx)
  exact h x l m hl ((D.forbidden_iff hl).mp hx)

end Local

end Rati.SLT.Sublevel.Region
