/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Refinement
import RatiSLT.Analytic.PathSelection
import RatiSLT.Phase.Signal

/-!
# Realizing prescribed covariance without changing the local singularities

Refine the observation by an independent, uniformly sampled coordinate
and a fair sign. A second bit, always on under the truth, absorbs the
unused likelihood mass. A signed column of any matrix now contributes
to the reference log likelihood with a common constant offset.

These are normalized models on the expanded observation space. The
factor cancels from every local likelihood ratio, so all geometric
assumptions, coefficients and local population integrals transfer by
the refinement theorems. Only the competition between references is
changed. The construction also admits arbitrary additional mean losses.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Design

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Signal Stream.LIL
open scoped ENNReal

variable {X J I : Type*} [MeasurableSpace X] {μ : Measure X}
  [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {v w : J → ℝ} {c d : ℝ}

def uniform (J : Type*) [Fintype J] [MeasurableSpace J] : Measure J :=
  (Fintype.card J : ℝ≥0∞)⁻¹ • Measure.count

instance uniform_probability : IsProbabilityMeasure (uniform J) where
  measure_univ := by
    change (Fintype.card J : ℝ≥0∞)⁻¹ * Measure.count (univ : Set J) = 1
    rw [← Finset.coe_univ,Measure.count_apply_finset,Finset.card_univ]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

omit [Nonempty J] in
theorem uniform_integral (f : J → ℝ) :
    ∫ j, f j ∂uniform J = (∑ j, f j) / Fintype.card J := by
  rw [uniform,integral_smul_measure,integral_count,smul_eq_mul]
  simp [div_eq_inv_mul]

abbrev Mark (J : Type*) := J × Observation

def sampleLaw (J : Type*) [Fintype J] [MeasurableSpace J] : Measure (Mark J) :=
  (uniform J).prod Signal.q

instance sample_probability : IsProbabilityMeasure (sampleLaw J) := by
  unfold sampleLaw
  infer_instance

def law (μ : Measure X) (J : Type*) [Fintype J] [MeasurableSpace J] : Measure (X × Mark J) :=
  μ.prod (sampleLaw J)

instance probability [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ J) := by
  unfold law
  infer_instance

theorem integral_mark (f : Mark J → ℝ) :
    ∫ x, f x ∂sampleLaw J =
      (∑ j, (f (j,true,true) / 2 + f (j,true,false) / 2)) / Fintype.card J := by
  rw [sampleLaw,integral_prod _ Integrable.of_finite,uniform_integral]
  simp only [integral_q]

theorem bit : ∀ᵐ x ∂sampleLaw J, x.2.1 = true :=
  (measurePreserving_snd (μ := uniform J) (ν := Signal.q)).quasiMeasurePreserving.ae ae_first

def score (v : J → ℝ) (x : Mark J) :=
  if x.2.2 then √(Fintype.card J : ℝ) * v x.1 else -(√(Fintype.card J : ℝ) * v x.1)

theorem mean (v : J → ℝ) : ∫ x, score v x ∂sampleLaw J = 0 := by
  rw [integral_mark,Finset.sum_eq_zero,zero_div]
  intro j _
  simp [score]
  ring

theorem dot (v w : J → ℝ) :
    ∫ x, score v x * score w x ∂sampleLaw J = ∑ j, v j * w j := by
  rw [integral_mark,div_eq_iff (by positivity),Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [score,↓reduceIte, Bool.false_eq_true,neg_mul_neg]
  linarith only [congrArg (fun t : ℝ => t * v j * w j)
    (sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card J)))]

omit [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem score_sub (v w : J → ℝ) (x : Mark J) :
    score (v - w) x = score v x - score w x := by
  simp only [score,Pi.sub_apply]
  split <;> ring

/-- A strictly positive probability is reserved for each unused bit. -/
def Admissible (v : J → ℝ) (c : ℝ) := ∀ x, score v x < c

def density (v : J → ℝ) (c : ℝ) (x : Mark J) :=
  (if x.2.1 then exp (score v x - c) else 1 - exp (score v x - c)) /
    (2 * Fintype.card J)

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem pos (hc : Admissible v c) (x : Mark J) : 0 < density v c x := by
  apply div_pos _ (by positivity)
  split
  · exact exp_pos _
  exact sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr (hc x)))

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem sum_one (v : J → ℝ) (c : ℝ) : ∑ x, density v c x = 1 := by
  rw [Fintype.sum_prod_type]
  have he (j) : ∑ x, density v c (j,x) = 1 / Fintype.card J := by
    simp [density,score,Fintype.sum_prod_type]
    ring
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

omit [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem available [Finite I] (V : I → J → ℝ) (d : I → ℝ) :
    ∀ᶠ c : ℝ in atTop, ∀ i, Admissible (V i) (d i + c) := by
  apply eventually_all.mpr
  intro i
  exact eventually_all.mpr fun x =>
    (tendsto_atTop_add_const_left _ _ tendsto_id).eventually_gt_atTop _

variable [IsProbabilityMeasure μ]

/-- A likelihood refinement by an independent coordinate and sign. -/
def channel (μ : Measure X) (hc : Admissible v c) :
    Refinement μ (law μ J) where
  read := Prod.fst
  law := measurePreserving_fst
  weight y := density v c y.2
  measurable := (measurable_of_countable (density v c)).comp measurable_snd
  pos := ae_of_all _ fun _ => pos hc _

/-- The new experiment inherits the entire local analytic structure. -/
def model (B : Basin μ) (hc : Admissible v c) := (channel μ hc).basin B

omit [IsProbabilityMeasure μ] in
theorem pmf [Fintype X] (B : Basin μ) (hc : Admissible v c) {z : Fin B.d → ℝ}
    (hp : ∀ x, 0 ≤ B.p z x) (hs : ∑ x, B.p z x = 1) :
    (∀ y, 0 ≤ (model B hc).p z y) ∧ ∑ y, (model B hc).p z y = 1 := by
  refine ⟨fun y => mul_nonneg (pos hc _).le (hp _),?_⟩
  change ∑ y : X × Mark J, density v c y.2 * B.p z y.1 = 1
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul,sum_one,one_mul,hs]

omit [IsProbabilityMeasure μ] in
theorem integral_density (B : Basin μ) (hc : Admissible v c) (z : Fin B.d → ℝ)
    (ν : Measure X) [SFinite ν] :
    ∫ y, (model B hc).p z y ∂ν.prod Measure.count = ∫ x, B.p z x ∂ν := by
  change ∫ y : X × Mark J, density v c y.2 * B.p z y.1 ∂ν.prod Measure.count = _
  simp_rw [mul_comm (density v c _)]
  rw [integral_prod_mul,integral_count,sum_one,mul_one]

theorem misspecified (B : Basin μ) (hc : Admissible v c)
    {z : Fin B.d → ℝ} (hz : z ∈ B.W) :
    ¬ ∀ y, ENNReal.ofReal ((model B hc).p z y) = law μ J {y} := by
  intro he
  obtain ⟨x,hx⟩ := B.standing.pos.exists
  obtain ⟨j⟩ := ‹Nonempty J›
  have hp : 0 < (model B hc).p z (x,j,false,true) := mul_pos (pos hc _) (hx _ hz)
  have hn : Signal.q {(false,true)} = 0 := by
    rw [Signal.q,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    simp [Signal.fair]
  have hu := he (x,j,false,true)
  unfold law sampleLaw at hu
  rw [← singleton_prod_singleton,Measure.prod_prod,← singleton_prod_singleton,
    Measure.prod_prod,hn,mul_zero,mul_zero] at hu
  exact (ENNReal.ofReal_pos.mpr hp).ne' hu

theorem reference (B : Basin μ) (hc : Admissible v c) :
    (model B hc).reference =ᵐ[law μ J] fun x =>
      B.reference x.1 + score v x.2 - (c + log (2 * Fintype.card J)) := by
  have he : ∀ᵐ y ∂law μ J, y.2.2.1 = true :=
    (measurePreserving_snd (μ := μ) (ν := sampleLaw J)).quasiMeasurePreserving.ae bit
  filter_upwards [he,(channel μ hc).law.quasiMeasurePreserving.ae B.standing.pos] with y hy hp
  have ht : 0 < B.p B.w₀ y.1 := hp _ B.standing.mem
  change log (density v c y.2 * B.p B.w₀ y.1) = _
  rw [log_mul (pos hc _).ne' ht.ne',density,ite_eq_left hy, log_div (exp_pos _).ne'
    (by positivity),log_exp,Basin.reference]
  ring

theorem integral (μ : Measure X) [IsProbabilityMeasure μ] (f : Mark J → ℝ) :
    ∫ x, f x.2 ∂law μ J = ∫ m, f m ∂sampleLaw J := by
  rw [law, integral_prod _ ((Integrable.of_finite (f := f)).comp_snd μ)]
  simp

theorem loss (B : Basin μ) (hc : Admissible v c) (hi : Integrable B.reference μ) :
    (model B hc).loss = B.loss + (c + log (2 * Fintype.card J)) := by
  have he := (channel μ hc).integral B.measurable_reference
  change ∫ x, B.reference x.1 ∂law μ J = _ at he
  have hr : Integrable (fun x => B.reference x.1) (law μ J) := hi.comp_fst _
  have hs : Integrable (fun x => score v x.2) (law μ J) :=
    Integrable.of_finite.comp_snd _
  change -(∫ x, (model B hc).reference x ∂law μ J) = -(∫ x, B.reference x ∂μ) + _
  rw [integral_congr_ae (reference B hc),integral_sub (show Integrable
    (fun x => B.reference x.1 + score v x.2) (law μ J) from hr.add hs) (integrable_const _),
    integral_add hr hs,integral,mean,he,integral_const,probReal_univ,one_smul]
  ring

theorem contrast (B C : Basin μ) (hc : Admissible v c) (hd : Admissible w d) :
    (model B hc).contrast (model C hd) =ᵐ[law μ J] fun y =>
      B.contrast C y.1 + score (v-w) y.2 + (d-c) := by
  filter_upwards [reference B hc,reference C hd] with y hy hz
  rw [Basin.contrast,Basin.contrast,Pi.sub_apply,Pi.sub_apply,hy,hz,score_sub]
  ring

theorem mean_contrast (B C : Basin μ) (hc : Admissible v c) (hd : Admissible w d)
    (hi : Integrable (B.contrast C) μ) :
    (model B hc).meanContrast (model C hd) = B.meanContrast C + (d-c) := by
  have he := (channel μ hc).integral (B.measurable_reference.sub C.measurable_reference)
  change ∫ y, B.contrast C y.1 ∂law μ J = ∫ x, B.contrast C x ∂μ at he
  have hr : Integrable (fun y => B.contrast C y.1) (law μ J) := hi.comp_fst _
  have hs : Integrable (fun y => score (v-w) y.2) (law μ J) :=
    Integrable.of_finite.comp_snd _
  have h : Integrable (fun y => B.contrast C y.1 + score (v-w) y.2) (law μ J) :=
    hr.add hs
  rw [Basin.meanContrast,integral_congr_ae (contrast B C hc hd),integral_add h
    (integrable_const _),integral_add hr hs, integral,mean,he,
    integral_const,probReal_univ,one_smul,add_zero]
  rfl

theorem centered (B C : Basin μ) (hc : Admissible v c) (hd : Admissible w d)
    (hi : Integrable (B.contrast C) μ) :
    (model B hc).refScore (model C hd) =ᵐ[law μ J] fun y =>
      B.refScore C y.1 + score (v-w) y.2 := by
  filter_upwards [contrast B C hc hd] with y hy
  rw [Basin.refScore,hy,mean_contrast B C hc hd hi,Basin.refScore]
  ring

/-- The common-reference case realizes the signed vector differences
exactly on the support of the truth. -/
theorem difference (B C : Basin μ) (hc : Admissible v c) (hd : Admissible w d)
    (he : B.reference =ᵐ[μ] C.reference) :
    (model B hc).refScore (model C hd) =ᵐ[law μ J] fun y => score (v-w) y.2 := by
  have hz : B.contrast C =ᵐ[μ] 0 := he.mono fun _ h => sub_eq_zero.mpr h
  have hi : Integrable (B.contrast C) μ := integrable_zero _ _ _ |>.congr hz.symm
  have hm : B.meanContrast C = 0 := by
    rw [Basin.meanContrast,integral_congr_ae hz]
    simp
  filter_upwards [centered B C hc hd hi,(channel μ hc).law.quasiMeasurePreserving.ae hz]
    with y hy ht
  change B.contrast C y.1 = 0 at ht
  rw [hy,Basin.refScore,ht,hm,sub_zero,zero_add]

theorem paired {f g : X × Mark J → ℝ}
    (hf : f =ᵐ[law μ J] fun y => score v y.2) (hg : g =ᵐ[law μ J] fun y => score w y.2) :
    cross (law μ J) f g = ∑ j, v j * w j := by
  refine (integral_congr_ae (hf.mul hg)).trans ?_
  exact (integral μ (fun y => score v y * score w y)).trans (dot v w)

/-! ## Adding an arbitrary positive semidefinite covariance -/

theorem finite_moment {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Finite Z] {ν : Measure Z} [IsFiniteMeasure ν] (f : Z → ℝ) (s : ℝ≥0∞) :
    MemLp f s ν := by
  obtain ⟨M,hM⟩ := (finite_range (fun z => ‖f z‖)).bddAbove
  exact MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable M
    (ae_of_all _ fun z => hM (mem_range_self z))

theorem second {f : X → ℝ} (hf : MemLp f 2 μ) (v : J → ℝ) :
    MemLp (fun y => f y.1 + score v y.2) 2 (law μ J) :=
  (hf.comp_measurePreserving measurePreserving_fst).add
    ((finite_moment (ν := sampleLaw J) (score v) 2).comp_measurePreserving
      (measurePreserving_snd (μ := μ)))

private theorem inner (v w : J → ℝ) (a b : ℝ) :
    ∫ m, (a + score v m) * (b + score w m) ∂sampleLaw J =
      a * b + ∑ j, v j * w j := by
  simp_rw [add_mul,mul_add]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    integral_const_mul,integral_mul_const,mean,mean,dot]
  simp

theorem covariance {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (v w : J → ℝ) :
    cross (law μ J) (fun y => f y.1 + score v y.2) (fun y => g y.1 + score w y.2) =
      cross μ f g + ∑ j, v j * w j := by
  have hi : Integrable (fun y => (f y.1 + score v y.2) * (g y.1 + score w y.2))
      (μ.prod (sampleLaw J)) :=
    (second hf v).integrable_mul (second hg w)
  unfold cross law
  rw [integral_prod _ hi]
  simp only [inner]
  rw [integral_add (show Integrable (fun x => f x * g x) μ from hf.integrable_mul hg)
    (integrable_const _),integral_const,probReal_univ,one_smul]

theorem covariance_shift {e r : ℝ} {s t : J → ℝ} (B C D E : Basin μ)
    (hc : Admissible v c) (hd : Admissible w d) (he : Admissible s e) (hr : Admissible t r)
    (h₁ : MemLp (B.contrast C) 2 μ) (h₂ : MemLp (D.contrast E) 2 μ) :
    cross (law μ J) ((model B hc).refScore (model C hd))
        ((model D he).refScore (model E hr)) =
      cross μ (B.refScore C) (D.refScore E) + ∑ j, (v j - w j) * (s j - t j) := by
  have hf := centered B C hc hd (h₁.integrable (by norm_num))
  have hg := centered D E he hr (h₂.integrable (by norm_num))
  exact (integral_congr_ae (hf.mul hg)).trans
    (covariance (B.refScore_score C h₁).second (D.refScore_score E h₂).second (v-w) (s-t))

open scoped MatrixOrder in
theorem factor [Fintype I] (R : Matrix I I ℝ) (hR : R.PosSemidef) :
    ∃ v : I → I → ℝ, ∀ i j, ∑ k, v i k * v j k = R i j := by
  classical
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hR.nonneg
  exact ⟨fun a k => B a k,fun i j => by simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose]⟩

/-- Arbitrary finite Gram increments and arbitrary changes of relative
mean loss on the same analytic models. Only an additive constant
common to all reference losses needs to be sufficiently large. -/
theorem augment (B : J → Basin μ) (hB : ∀ i, Integrable (B i).reference μ)
    (d : J → ℝ) (R : Matrix J J ℝ) (hR : R.PosSemidef) :
    ∃ V : J → J → ℝ, ∀ᶠ t : ℝ in atTop, ∃ h : ∀ i, Admissible (V i) (d i + t),
      let D := fun i => model (B i) (h i)
      (∀ i, (D i).loss = (B i).loss + d i + (t + log (2 * Fintype.card J))) ∧
      ∀ i j k l, MemLp ((B i).contrast (B j)) 2 μ → MemLp ((B k).contrast (B l)) 2 μ →
        cross (law μ J) ((D i).refScore (D j)) ((D k).refScore (D l)) =
          cross μ ((B i).refScore (B j)) ((B k).refScore (B l)) +
            (R i k - R i l - R j k + R j l) := by
  obtain ⟨V,hV⟩ := factor R hR
  refine ⟨V,?_⟩
  filter_upwards [available V d] with t ht
  refine ⟨ht,fun i => ?_,fun i j k l h₁ h₂ => ?_⟩
  · rw [loss _ _ (hB i)]
    ring
  rw [covariance_shift _ _ _ _ _ _ _ _ h₁ h₂]
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,hV]
  ring

/-- A coordinate permutation preserves the truth, even for arbitrary
base observation spaces. -/
def relabel (X : Type*) (e : Equiv.Perm J) : Equiv.Perm (X × Mark J) :=
  (Equiv.refl X).prodCongr (e.prodCongr (Equiv.refl Observation))

omit [Nonempty J] in
theorem preserves (μ : Measure X) [IsProbabilityMeasure μ] (e : Equiv.Perm J) :
    MeasurePreserving (relabel X e) (law μ J) (law μ J) := by
  have hm : Measurable e := measurable_of_countable _
  have hc : MeasurePreserving e Measure.count Measure.count := by
    refine ⟨hm,?_⟩
    ext s hs
    rw [Measure.map_apply hm hs,Measure.count_apply (hs.preimage hm),Measure.count_apply hs,
      ← e.injective.encard_image,image_preimage_eq s e.surjective]
  exact (MeasurePreserving.id μ).prod
    ((hc.smul_measure (Fintype.card J : ℝ≥0∞)⁻¹).prod (MeasurePreserving.id Signal.q))

omit [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem permute {Y : Type*} {u t : J → Y}
    (h : ∀ F : Y → ℝ, ∑ j, F (u j) = ∑ j, F (t j)) :
    ∃ e : Equiv.Perm J, ∀ j, t (e j) = u j := by
  classical
  have he (y : Y) : Fintype.card { j // u j = y } = Fintype.card { j // t j = y } := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have h' := h (fun x => if x = y then 1 else 0)
    rw [← Finset.sum_filter,← Finset.sum_filter] at h'
    simpa using h'
  let e := fun y => Fintype.equivOfCardEq (he y)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

omit [IsProbabilityMeasure μ] in
theorem permuted_density (B : Basin μ) (hv : Admissible v c) (hw : Admissible w c)
    (e : Equiv.Perm J) (he : ∀ j, w (e j) = v j) (z : Fin B.d → ℝ) (y : X × Mark J) :
    (model B hw).p z (relabel X e y) = (model B hv).p z y := by
  change density w c (e y.2.1,y.2.2) * B.p z y.1 = density v c y.2 * B.p z y.1
  simp only [density,score,he]

omit [IsProbabilityMeasure μ] in
/-- The *entire* empirical free energy surface, for every sample,
date and temperature, transports under the same relabeling. -/
theorem permuted_energy {Ω : Type*} (B : Basin μ) (hv : Admissible v c)
    (hw : Admissible w c) (e : Equiv.Perm J) (he : ∀ j, w (e j) = v j)
    (Xs : ℕ → Ω → X × Mark J) (β : ℝ) (x : ℕ × Ω) :
    (model B hw).energy β (fun i => relabel X e ∘ Xs i) x =
      (model B hv).energy β Xs x := by
  change freeEnergy (d := B.d) (model B hw).p B.W B.φ β (fun i => relabel X e ∘ Xs i)
    x.1 x.2 = freeEnergy (d := B.d) (model B hv).p B.W B.φ β Xs x.1 x.2
  simp only [freeEnergy,evidence,empiricalNegativeLogLikelihood,comp_apply,
    permuted_density B hv hw e he]

end Rati.SLT.Phase.Basin.Design
