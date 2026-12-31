/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.Linarith

/-!
# Independent products for comparisons of Gaussian monomials

Two nested monomials share coordinates. Their ratio, outside a null
set, uses exactly the coordinates in the difference of the two sets.
Thus successive ratios in any strictly nested family are independent.

This file treats arbitrary disjoint nonempty blocks, with a possibly
different positive variance in every coordinate. The input is the
limiting law, so none of these results assumes independent coordinates
of the original observations.
-/

@[expose] public section

noncomputable section
namespace Rati.SLT.Phase.GaussianProducts

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open scoped NNReal ProbabilityTheory ENNReal

variable {K J : Type*} [Fintype K] {v : K → ℝ≥0} {S : Finset K}

abbrev law (v : K → ℝ≥0) := Measure.pi fun i => gaussianReal 0 (v i)

def factor (S : Finset K) (z : K → ℝ) := ∏ i ∈ S, z i

def chance (v : K → ℝ≥0) (S : Finset K) (U : Set ℝ) :=
  (law v).real (factor S ⁻¹' U)

omit [Fintype K] in
theorem continuous (S : Finset K) : Continuous (factor S) :=
  continuous_finsetProd _ fun i _ => continuous_apply i

theorem evaluation (v : K → ℝ≥0) (i : K) :
    MeasurePreserving (fun z => z i) (law v) (gaussianReal 0 (v i)) :=
  measurePreserving_eval _ i

theorem coordinates (v : K → ℝ≥0) : iIndepFun (fun i z => z i) (law v) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

theorem normal (v : K → ℝ≥0) (i : K) :
    HasGaussianLaw (fun z => z i) (law v) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [(evaluation v i).map_eq]
  infer_instance

variable {B : J → Finset K}

/-- Joint independence of the products of coordinates in disjoint
blocks. Neither equal sizes nor equal variances are needed. -/
theorem independent [Finite J] (v : K → ℝ≥0) (hd : Pairwise (onFun Disjoint B)) :
    iIndepFun (fun i => factor (B i)) (law v) := by
  let := Fintype.ofFinite J
  let L : (K → ℝ) →L[ℝ] ((i : J) → ↥(B i) → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.val
  have hg : HasGaussianLaw (fun z i (k : B i) => z k.val) (law v) :=
    ((coordinates v).hasGaussianLaw (normal v)).map L
  have hd' : iIndepFun (fun i z (k : B i) => z k.val) (law v) := by
    refine HasGaussianLaw.iIndepFun_of_covariance_eval
      (X := fun i (k : B i) (z : K → ℝ) => z k.val) hg ?_
    intro i j hij k l
    have hn : k.val ≠ l.val := fun he =>
      Finset.disjoint_left.mp (hd hij) k.property (he.symm ▸ l.property)
    exact ((coordinates v).indepFun hn).covariance_eq_zero
      (normal v k.val).memLp_two (normal v l.val).memLp_two
  have he (i : J) :
      factor (B i) = (fun x : ↥(B i) → ℝ => ∏ k, x k) ∘ fun z k => z k.val := by
    funext z
    exact Finset.prod_subtype _ (fun _ => Iff.rfl) _
  rw [funext he]
  exact hd'.comp _ fun i => (continuous_finsetProd _ fun k _ => continuous_apply k).measurable

theorem joint [Fintype J] (v : K → ℝ≥0) (hd : Pairwise (onFun Disjoint B))
    {U : J → Set ℝ} (hu : ∀ i, MeasurableSet (U i)) :
    (law v).real {z | ∀ i, factor (B i) z ∈ U i} = ∏ i, chance v (B i) (U i) := by
  have he := (independent v hd).measure_inter_preimage_eq_mul Finset.univ
    (sets := U) (fun i _ => hu i)
  simp only [Finset.mem_univ, Set.iInter_true] at he
  simp only [chance, measureReal_def, ofPred_forall, ← ENNReal.toReal_prod]
  exact congrArg ENNReal.toReal he

variable (hv : ∀ i, v i ≠ 0)

include hv in
theorem all_nonzero : ∀ᵐ z ∂law v, ∀ i, z i ≠ 0 := by
  refine ae_all_iff.mpr fun i => ?_
  have h : ∀ᵐ x ∂gaussianReal 0 (v i), x ≠ 0 := by
    simpa [ae_iff] using gaussianReal_absolutelyContinuous 0 (hv i) (measure_singleton (0 : ℝ))
  exact (evaluation v i).quasiMeasurePreserving.ae h

include hv in
theorem nonzero (S : Finset K) : ∀ᵐ z ∂law v, factor S z ≠ 0 := by
  filter_upwards [all_nonzero hv] with z hz
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hz i

/-- Reflection of just one coordinate preserves the product measure. -/
theorem reflection [DecidableEq K] (v : K → ℝ≥0) (k : K) :
    MeasurePreserving (fun z i => if k = i then -z i else z i) (law v) (law v) := by
  let f (i : K) (x : ℝ) := if k = i then -x else x
  have hm (i : K) : Measurable (f i) := by
    unfold f
    split_ifs <;> fun_prop
  have he (i : K) : (gaussianReal 0 (v i)).map (f i) = gaussianReal 0 (v i) := by
    unfold f
    split_ifs
    · rw [gaussianReal_map_neg, neg_zero]
    exact Measure.map_id
  have (i : K) : IsProbabilityMeasure ((gaussianReal 0 (v i)).map (f i)) :=
    by rw [he i]; infer_instance
  refine ⟨Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  exact (Measure.pi_map_pi (μ := fun i => gaussianReal 0 (v i))
    (f := f) (fun i => (hm i).aemeasurable)).trans (congrArg Measure.pi (funext he))

theorem symmetric (v : K → ℝ≥0) (hs : S.Nonempty) :
    ((law v).map (factor S)).map (fun x => -x) = (law v).map (factor S) := by
  classical
  obtain ⟨k,hk⟩ := hs
  let R := fun z : K → ℝ => fun i => if k = i then -z i else z i
  have hm : MeasurePreserving R (law v) (law v) := reflection v k
  have he : (fun x => -x) ∘ factor S = factor S ∘ R := by
    funext z
    simp only [comp_apply, factor, ← S.prod_erase_mul _ hk]
    rw [show R z k = -z k from ite_eq_left rfl, mul_neg]
    congr 2
    exact Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.mem_erase.mp hi).1.symm).symm
  rw [Measure.map_map measurable_neg (continuous S).measurable, he,
    ← Measure.map_map (continuous S).measurable hm.measurable, hm.map_eq]


include hv

/-- Conditioning on all but one factor yields a Gaussian scale
mixture. The mixing scale is almost surely nonzero. -/
theorem null_iff (hs : S.Nonempty) {U : Set ℝ} (hu : MeasurableSet U) :
    (law v).map (factor S) U = 0 ↔ volume U = 0 := by
  classical
  obtain ⟨i,hi⟩ := hs
  let T := S.erase i
  let g (z : K → ℝ) := (factor T z, z i)
  let m (w : ℝ × ℝ) := w.1 * w.2
  have ht := (continuous T).measurable
  have hm : Measurable m := measurable_fst.mul measurable_snd
  have hg : Measurable g := ht.prodMk (measurable_pi_apply _)
  have he : factor S = m ∘ g := funext fun z => (S.prod_erase_mul z hi).symm
  have hI : IndepFun (factor T) (fun z => z i) (law v) := by
    have hh := (coordinates v).indepFun_finsetProd_of_notMem
      (fun i => measurable_pi_apply i) (s := T) (Finset.notMem_erase i S)
    unfold factor
    simpa only [Finset.prod_fn] using hh
  have hE : (law v).map g = ((law v).map (factor T)).prod (gaussianReal 0 (v i)) := by
    have hh := hI.map_prod_eq_prod_map_map ht.aemeasurable (measurable_pi_apply i).aemeasurable
    rw [(evaluation v i).map_eq] at hh
    exact hh
  have hz : ∀ᵐ r ∂(law v).map (factor T), r ≠ 0 :=
    (ae_map_iff ht.aemeasurable (measurableSet_singleton 0).compl).mpr (nonzero hv T)
  have hz' (r : ℝ) (hr : r ≠ 0) :
      gaussianReal 0 (v i) (Prod.mk r ⁻¹' (m ⁻¹' U)) = 0 ↔ volume U = 0 := by
    change gaussianReal 0 (v i) ((fun x : ℝ => r * x) ⁻¹' U) = 0 ↔ _
    have hmul : Measurable (fun x : ℝ => r * x) := measurable_const.mul measurable_id
    rw [← Measure.map_apply hmul hu, gaussianReal_map_const_mul]
    have hn : NNReal.mk (r^2) (sq_nonneg r) * v i ≠ 0 :=
      mul_ne_zero (fun h => pow_ne_zero 2 hr (congrArg NNReal.toReal h)) (hv i)
    exact ⟨fun h => gaussianReal_absolutelyContinuous' _ hn h,
      fun h => gaussianReal_absolutelyContinuous _ hn h⟩
  have : IsProbabilityMeasure ((law v).map (factor T)) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  rw [he, ← Measure.map_map hm hg, Measure.map_apply hm hu, hE,
    Measure.measure_prod_null (hm hu)]
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := (hz.and h).exists
    exact (hz' r hr).mp he
  intro h
  exact hz.mono fun r hr => (hz' r hr).mpr h

theorem equivalent (hs : S.Nonempty) :
    (law v).map (factor S) ≪ volume ∧ volume ≪ (law v).map (factor S) :=
  ⟨Measure.AbsolutelyContinuous.mk fun _ hu => (null_iff hv hs hu).mpr,
    Measure.AbsolutelyContinuous.mk fun _ hu => (null_iff hv hs hu).mp⟩

theorem positive (hs : S.Nonempty) {l r : ℝ} (hlr : l < r) :
    0 < chance v S (Ioo l r) := by
  rw [chance, measureReal_def, ← Measure.map_apply (continuous S).measurable measurableSet_Ioo]
  refine ENNReal.toReal_pos (fun hz => ?_) (measure_ne_top _ _)
  have he := (equivalent hv hs).2 hz
  rw [Real.volume_Ioo] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)).ne' he


theorem interval_lt (hs : S.Nonempty) {l r : ℝ} (hl : 0 < l) :
    chance v S (Ioo l r) < chance v S (Ioi 0) := by
  have hd : Disjoint (factor S ⁻¹' Ioo 0 l) (factor S ⁻¹' Ioo l r) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.not_ge h'.1.le
  have hm := measureReal_union (μ := law v) hd ((continuous S).measurable measurableSet_Ioo)
  have hu : factor S ⁻¹' Ioo 0 l ∪ factor S ⁻¹' Ioo l r ⊆ factor S ⁻¹' Ioi 0 :=
    fun _ h => Or.elim h (fun he => he.1) (fun he => hl.trans he.1)
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (positive hv hs hl))
    (hm.ge.trans (measureReal_mono hu))

omit hv in
theorem exhaust {l r : ℕ → ℝ} (hl : Antitone l) (hr : Monotone r) (hp : ∀ n, 0 < l n)
    (hl' : Tendsto l atTop (𝓝 0)) (hr' : Tendsto r atTop atTop) (S : Finset K) :
    Tendsto (fun n => chance v S (Ioo (l n) (r n))) atTop (𝓝 (chance v S (Ioi 0))) := by
  let U := fun n => factor S ⁻¹' Ioo (l n) (r n)
  have hm : Monotone U := fun _ _ hij => preimage_mono (Ioo_subset_Ioo (hl hij) (hr hij))
  have he : ⋃ n, U n = factor S ⁻¹' Ioi 0 := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact (hp n).trans hn.1
    intro hz
    exact ((hl'.eventually (gt_mem_nhds (show 0 < factor S z from hz))).and
      (hr'.eventually_gt_atTop (factor S z))).exists
  have ht := tendsto_measure_iUnion_atTop (μ := law v) hm
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht


omit hv in
/-- The entire vector of ratios after cancellation has product law,
even if some original monomials share all but one of their factors. -/
theorem product_law [Fintype J] (v : K → ℝ≥0) (hd : Pairwise (onFun Disjoint B)) :
    (law v).map (fun z i => factor (B i) z) =
      Measure.pi (fun i => (law v).map (factor (B i))) :=
  (independent v hd).map_fun_eq_pi_map (fun i => (continuous (B i)).measurable.aemeasurable)

variable [Finite J]

theorem avoids (hs : ∀ i, (B i).Nonempty) (d : J → ℝ) :
    ∀ᵐ z ∂law v, ∀ i, factor (B i) z ≠ d i := by
  refine ae_all_iff.mpr fun i => ?_
  have hz := (equivalent hv (hs i)).1 (measure_singleton (d i))
  rw [Measure.map_apply (continuous _).measurable (measurableSet_singleton _)] at hz
  simpa [ae_iff, preimage] using hz

/-- A bounded positive box has probability strictly between zero
and the positive orthant probability. -/
theorem box [Nonempty J] (hd : Pairwise (onFun Disjoint B)) (hs : ∀ i, (B i).Nonempty)
    {l r : J → ℝ} (hl : ∀ i, 0 < l i) (hr : ∀ i, l i < r i) :
    (law v).real {z | ∀ i, factor (B i) z ∈ Ioo (l i) (r i)} ∈
      Ioo 0 ((law v).real {z | ∀ i, 0 < factor (B i) z}) := by
  let := Fintype.ofFinite J
  have he : {z | ∀ i, 0 < factor (B i) z} =
      {z | ∀ i, factor (B i) z ∈ Ioi 0} := rfl
  rw [he, joint v hd (U := fun i => Ioo (l i) (r i)) (fun _ => measurableSet_Ioo),
    joint v hd (U := fun _ => Ioi 0) (fun _ => measurableSet_Ioi)]
  have hp (i) := positive hv (hs i) (hr i)
  exact ⟨Finset.prod_pos fun i _ => hp i, Finset.prod_lt_prod_of_nonempty₀
    (fun i _ => hp i) (fun i _ => interval_lt hv (hs i) (hl i)) Finset.univ_nonempty⟩

omit hv in
/-- The upper bound is sharp as all endpoints tend outwards,
with arbitrary coordinate-specific speeds. -/
theorem box_limit (v : K → ℝ≥0) (hd : Pairwise (onFun Disjoint B))
    {l r : ℕ → J → ℝ} (hl : ∀ i, Antitone (fun n => l n i))
    (hr : ∀ i, Monotone (fun n => r n i)) (hp : ∀ n i, 0 < l n i)
    (hl' : ∀ i, Tendsto (fun n => l n i) atTop (𝓝 0))
    (hr' : ∀ i, Tendsto (fun n => r n i) atTop atTop) :
    Tendsto (fun n => (law v).real {z | ∀ i, factor (B i) z ∈ Ioo (l n i) (r n i)}) atTop
      (𝓝 ((law v).real {z | ∀ i, 0 < factor (B i) z})) := by
  let := Fintype.ofFinite J
  have he (n : ℕ) := joint v hd (U := fun i => Ioo (l n i) (r n i)) (fun _ => measurableSet_Ioo)
  have hh := joint v hd (U := fun _ => Ioi 0) (fun _ => measurableSet_Ioi)
  change (law v).real {z | ∀ i, 0 < factor (B i) z} = _ at hh
  simp only [he, hh]
  exact tendsto_finsetProd _ fun i _ =>
    exhaust (hl i) (hr i) (fun n => hp n i) (hl' i) (hr' i) (B i)

end Rati.SLT.Phase.GaussianProducts
