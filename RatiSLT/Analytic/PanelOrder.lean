/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PanelExperiment

/-!
# Ordering the critical panel experiments

Multiplying every hidden signal by the same factor in [0, 1] is a
Gaussian garbling. At any strict attenuation, equality of the two
limiting decision values holds precisely when the stronger experiment
already has an optimal constant action. This applies separately to
every finite decision problem and to arbitrary mixtures of signals.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Local

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function Frequencies
open Rati.Learning Rati.Math

variable {Ω Ω' Y α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [Fintype Y] {p : ProbDist Y ℝ} {N : ℕ → ℕ} {D : ℕ → Source P Y}
  {V : Ω' → Y → ℝ} {a b : ℝ}

theorem mixture_continuous (p : ProbDist Y ℝ) (hv : AEMeasurable V Q) :
    Continuous (mixture p Q V) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let c := exp (envelope p z) + 1
  have ht := ((envelope_continuous p).tendsto z).rexp.eventually_lt_const
    (show exp (envelope p z) < c from lt_add_one _)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => c)
    (.of_forall fun x => ((gaussian_at p x).measurable.comp_aemeasurable hv).aestronglyMeasurable)
    ?_ (integrable_const c) (.of_forall fun ω => ?_)
  · filter_upwards [ht] with x hx
    exact .of_forall fun ω => by
      rw [Real.norm_of_nonneg (show 0 ≤ gaussian p x (V ω) from (exp_pos _).le)]
      exact (gaussian_bound _ _ _).trans hx.le
  exact ((gaussian_continuous p).comp
    (continuous_id.prodMk (continuous_const (y := V ω)))).tendsto z

theorem gaussian_split (h : a ^ 2 + b ^ 2 = 1) (p : ProbDist Y ℝ) (z y u : Y → ℝ) :
    gaussian p (a • z + b • y) u = gaussian p z (a • u) * gaussian p y (b • u) := by
  rw [gaussian, gaussian, gaussian, ← exp_add, ← Finset.sum_add_distrib]
  refine congrArg exp (Finset.sum_congr rfl fun i _ => ?_)
  simp only [limitCell, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_div]
  congr 1
  linear_combination (u i)^2 * h

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {R : Measure α} [IsProbabilityMeasure R] {Z : α → Y → ℝ}
  {μ : Measure (Y → ℝ)} [IsProbabilityMeasure μ]

omit [MeasurableSingletonClass Y] in
theorem mapped_null (g : Null p R Z) [IsProbabilityMeasure (R.map Z)] :
    Null p (R.map Z) id := by
  have hm := g.limit.aemeasurable_limit
  refine ⟨⟨g.limit.forall_aemeasurable, aemeasurable_id, ?_⟩, ?_, ?_, ?_⟩
  · have he : (⟨(R.map Z).map id, by rw [Measure.map_id]; infer_instance⟩ :
        ProbabilityMeasure (Y → ℝ)) = ⟨R.map Z, inferInstance⟩ := Subtype.ext Measure.map_id
    rw [he]
    exact g.limit.tendsto
  · rw [Measure.map_id]
    exact g.gaussian
  · intro y
    simp only [id_eq]
    rw [integral_map hm (continuous_apply y).aestronglyMeasurable]
    exact g.mean y
  intro x y
  simp only [id_eq]
  rw [covariance_map (continuous_apply x).aestronglyMeasurable
    (continuous_apply y).aestronglyMeasurable hm]
  exact g.cov x y

omit [MeasurableSingletonClass Y] in
theorem null_rotation (g : Null p μ id) (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun z => a • z.1 + b • z.2) (μ.prod μ) μ := by
  classical
  have hg : IsGaussian μ := by simpa using g.gaussian
  refine ⟨by fun_prop, Gaussian.rotation (fun L => ?_) hab⟩
  conv_lhs => enter [2, z]; rw [Gaussian.dual_sum L z]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun y _ => ?_
    rw [integral_mul_const, show ∫ z, z y ∂μ = 0 from g.mean y, zero_mul]
  intro i _
  exact ((IsGaussian.integrable_id (μ := μ)).eval i).mul_const _

theorem null_support (g : Null p μ id) : μ.support = tangent p.toPMF.toMeasure := by
  simpa only [Measure.map_id] using g.support

/-- The conditional Gaussian average of the large likelihood is
exactly the small likelihood, pointwise in the current observation. -/
theorem LocalLaw.smooth (h : LocalLaw D p N Q V) (g : Null p μ id)
    (hab : a ^ 2 + b ^ 2 = 1) (z : Y → ℝ) :
    Integrable (fun y => mixture p Q V (a • z + b • y)) μ ∧
    (∫ y, mixture p Q V (a • z + b • y) ∂μ) = mixture p Q (fun x => a • V x) z := by
  let k (y : Y → ℝ) (x : Ω') := gaussian p (a • z + b • y) (V x)
  let c (x) := gaussian p z (a • V x)
  have hc : Integrable c Q := by
    refine .of_bound (((gaussian_at p z).measurable.comp_aemeasurable
      (h.limit.aemeasurable_limit.const_smul a)).aestronglyMeasurable)
      (exp (envelope p z)) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ gaussian p z _ from (exp_pos _).le)]
    exact gaussian_bound _ _ _
  have he : ∀ᵐ x ∂Q, Integrable (fun y => k y x) μ ∧ (∫ y, k y x ∂μ) = c x := by
    filter_upwards [h.tangent_ae] with x hx
    have ht := tangent_smul hx b
    simp only [k, gaussian_split hab]
    exact ⟨(integrable_gaussian g ht).const_mul _, by
      rw [integral_const_mul, show (∫ y, gaussian p y (b • V x) ∂μ) = 1 from
        gaussian_mean g ht, mul_one]⟩
  have hm : AEMeasurable (fun t : (Y → ℝ) × Ω' => (a • z + b • t.1, V t.2))
      (μ.prod Q) :=
    (show Measurable (fun t : (Y → ℝ) × Ω' => a • z + b • t.1) by fun_prop).aemeasurable.prodMk
      (h.limit.aemeasurable_limit.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hk : AEStronglyMeasurable (uncurry k) (μ.prod Q) :=
    ((gaussian_continuous p).measurable.comp_aemeasurable hm).aestronglyMeasurable
  have hi : Integrable (uncurry k) (μ.prod Q) := by
    refine (integrable_prod_iff' hk).mpr ⟨he.mono fun _ hx => hx.1, hc.congr ?_⟩
    filter_upwards [he] with x hx
    exact hx.2.symm.trans (integral_congr_ae (.of_forall fun y =>
      (Real.norm_of_nonneg (show 0 ≤ k y x from (exp_pos _).le)).symm))
  exact ⟨hi.integral_prod_left, (integral_integral_swap hi).trans
    (integral_congr_ae (he.mono fun _ hx => hx.2))⟩

/-! ## A sharp comparison for each decision -/

variable {W : Type*} [Fintype W] [Nonempty W]

def best (F : W → (Y → ℝ) → ℝ) (z : Y → ℝ) := finMax fun w => F w z

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] in
theorem best_continuous {F : W → (Y → ℝ) → ℝ} (hc : ∀ w, Continuous (F w)) :
    Continuous (best F) :=
  Continuous.finset_sup'_apply (f := F) Finset.univ_nonempty fun w _ => hc w

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] [IsProbabilityMeasure μ] in
theorem best_integrable [Finite Y] {F : W → (Y → ℝ) → ℝ}
    (hc : ∀ w, Continuous (F w)) (hi : ∀ w, Integrable (F w) μ) :
    Integrable (best F) μ := by
  refine (integrable_finsetSum Finset.univ (fun i _ => (hi i).norm)).mono'
    (best_continuous hc).aestronglyMeasurable (.of_forall fun z => ?_)
  obtain ⟨w, hw⟩ := finMax_exists (fun i => F i z)
  rw [best, hw]
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ w)

theorem smooth_support (g : Null p μ id) (hb : b ≠ 0) {z : Y → ℝ} (hz : z ∈ μ.support)
    {F G : (Y → ℝ) → ℝ} (hc : Continuous F) (hd : Continuous G)
    (he : ∀ᵐ y ∂μ, F (a • z + b • y) = G (a • z + b • y)) : F =ᵐ[μ] G := by
  have hu := null_support g
  have ht (w : Y → ℝ) (hw : w ∈ μ.support) : b⁻¹ • (w - a • z) ∈ μ.support := by
    rw [hu] at hw hz ⊢
    refine tangent_smul ?_ _
    have hh := tangent_smul hz a
    constructor
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hw.1, hh.1, sub_zero]
    intro y hy
    simp only [Pi.sub_apply, hw.2 y hy, hh.2 y hy, sub_zero]
  have hr : Continuous (fun y : Y → ℝ => a • z + b • y) := by fun_prop
  have he' := Measure.support_subset_of_isClosed (μ := μ)
    (t := {y | F (a • z + b • y) = G (a • z + b • y)})
    (isClosed_eq (hc.comp hr) (hd.comp hr)) he
  filter_upwards [Measure.support_mem_ae] with w hw
  simpa only [mem_ofPred_eq, smul_inv_smul₀ hb, add_sub_cancel] using he' (ht w hw)

/-- For arbitrary continuous scores with integrable absolute values,
optimizing after Gaussian smoothing loses value precisely when no
fixed action was optimal almost everywhere. -/
theorem smooth_best (g : Null p μ id) (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0)
    {F G : W → (Y → ℝ) → ℝ} (hc : ∀ w, Continuous (F w)) (hi : ∀ w, Integrable (F w) μ)
    (hd : ∀ w, Continuous (G w))
    (he : ∀ w z, (∫ y, F w (a • z + b • y) ∂μ) = G w z) :
    let blind := finMax fun w => ∫ z, F w z ∂μ
    let small := ∫ z, best G z ∂μ
    let large := ∫ z, best F z ∂μ
    blind ≤ small ∧ small ≤ large ∧ (small = large ↔ large = blind) := by
  let τ (t : (Y → ℝ) × (Y → ℝ)) := a • t.1 + b • t.2
  have hτ : MeasurePreserving τ (μ.prod μ) μ := null_rotation g hab
  have hF (w) : Integrable (F w ∘ τ) (μ.prod μ) :=
    (hτ.integrable_comp (hc w).aestronglyMeasurable).mpr (hi w)
  have hj (w) : Integrable (G w) μ :=
    (hF w).integral_prod_left.congr (.of_forall (he w))
  have ha (w) : ∫ z, F w z ∂μ = ∫ z, G w z ∂μ := by
    have hm := integral_map hτ.measurable.aemeasurable
      ((hc w).aestronglyMeasurable (μ := (μ.prod μ).map τ))
    rw [hτ.map_eq] at hm
    exact hm.trans ((integral_prod _ (hF w)).trans (integral_congr_ae (.of_forall (he w))))
  have hG := best_integrable hd hj
  have hH : Integrable (best F ∘ τ) (μ.prod μ) :=
    (hτ.integrable_comp (best_continuous hc).aestronglyMeasurable).mpr (best_integrable hc hi)
  let H (z) := ∫ y, best F (a • z + b • y) ∂μ
  have hI : Integrable H μ := hH.integral_prod_left
  have hJ : ∫ z, H z ∂μ = ∫ z, best F z ∂μ := by
    have hm := integral_map hτ.measurable.aemeasurable
      ((best_continuous hc).aestronglyMeasurable (μ := (μ.prod μ).map τ))
    rw [hτ.map_eq] at hm
    exact (integral_prod _ hH).symm.trans hm.symm
  have hx : ∀ᵐ z ∂μ, ∀ w, Integrable (fun y => F w (a • z + b • y)) μ :=
    ae_all_iff.mpr fun w => (hF w).prod_right_ae
  have hy : ∀ᵐ z ∂μ, Integrable (fun y => best F (a • z + b • y)) μ := hH.prod_right_ae
  have hu : best G ≤ᵐ[μ] H := by
    filter_upwards [hx, hy] with z hz ht
    refine finMax_le_iff.mpr fun w => ?_
    change G w z ≤ _
    rw [← he w z]
    exact integral_mono (hz w) ht (fun y => le_finMax (fun i => F i (a • z + b • y)) w)
  have hl : (finMax fun w => ∫ z, F w z ∂μ) ≤ ∫ z, best G z ∂μ :=
    finMax_le_iff.mpr fun w => (ha w).trans_le
      (integral_mono (hj w) hG (fun z => le_finMax (fun i => G i z) w))
  have hr := (integral_mono_ae hG hI hu).trans_eq hJ
  refine ⟨hl, hr, fun eq => ?_, fun eq => hr.antisymm (eq.trans_le hl)⟩
  have heq := (integral_eq_iff_of_ae_le hG hI hu).mp (eq.trans hJ.symm)
  obtain ⟨z, hz, h₁, h₂, h₃⟩ :=
    ((show ∀ᵐ z ∂μ, z ∈ μ.support from Measure.support_mem_ae).and
      (hx.and (hy.and heq))).exists
  obtain ⟨w, hw⟩ := finMax_exists (fun i => G i z)
  have h₄ : ∀ᵐ y ∂μ, F w (a • z + b • y) = best F (a • z + b • y) :=
    (integral_eq_iff_of_ae_le (h₁ w) h₂ (.of_forall fun y =>
      le_finMax (fun i => F i (a • z + b • y)) w)).mp
      ((he w z).trans (hw.symm.trans h₃))
  have hw' := smooth_support g hb hz (hc w) (best_continuous hc) h₄
  exact le_antisymm ((integral_congr_ae hw').symm.trans_le
    (le_finMax (fun i => ∫ z, F i z ∂μ) w)) (hl.trans hr)

/-! ## Ordering arbitrary latent experiments -/

variable {I : Type*} [Fintype I] {T S : I → Type*}
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
  {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
  {A : ∀ i, T i → Y → ℝ} {D : ∀ i, ℕ → Source (P i) Y}
  (g : Null p R Z) (h : ∀ i, LocalLaw (D i) p N (M i) (A i))

def attenuate (a : ℝ) (A : ∀ i, T i → Y → ℝ) (i : I) (x : T i) := a • A i x

include g h in
/-- Exact strictness for every individual decision, including
asymmetric losses or arbitrary priors absorbed into the payoff. -/
theorem decision_order (ha : |a| < 1) (u : I → W → ℝ) :
    let blind := reward u 1
    let small := evaluate p M (attenuate a A) R Z (reward u)
    let large := evaluate p M A R Z (reward u)
    blind ≤ small ∧ small ≤ large ∧ (small = large ↔ large = blind) := by
  let μ := R.map Z
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff g.limit.aemeasurable_limit).mpr inferInstance
  have gn := mapped_null g
  let b := √(1 - a ^ 2)
  have hp : 0 < 1 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have hb : 0 < b := sqrt_pos.mpr hp
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [show b ^ 2 = _ from sq_sqrt hp.le]; ring
  let F (w : W) (z) := ∑ i, mixture p (M i) (A i) z * u i w
  let G (w : W) (z) := ∑ i, mixture p (M i) (attenuate a A i) z * u i w
  have hc (w) : Continuous (F w) := continuous_finsetSum _ fun i _ =>
    (mixture_continuous _ (h i).limit.aemeasurable_limit).mul continuous_const
  have hd (w) : Continuous (G w) := continuous_finsetSum _ fun i _ =>
    (mixture_continuous _ ((h i).limit.aemeasurable_limit.const_smul a)).mul continuous_const
  have hj (w) (i) (_ : i ∈ Finset.univ) :
      Integrable (fun z => mixture p (M i) (A i) z * u i w) μ :=
    ((h i).integrable gn).mul_const _
  have hi (w) : Integrable (F w) μ := integrable_finsetSum _ (hj w)
  have he (w z) : (∫ y, F w (a • z + b • y) ∂μ) = G w z := by
    have hr (i) := (h i).smooth gn hab z
    unfold F G
    rw [integral_finsetSum _ (fun i _ => (hr i).1.mul_const _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, (hr i).2]
    rfl
  have hh := smooth_best gn hab hb.ne' hc hi hd he
  have hf : (fun w => ∫ z, F w z ∂μ) = fun w => ∑ i, (1 : I → ℝ) i * u i w := by
    funext w
    unfold F
    rw [integral_finsetSum _ (hj w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, show ∫ z, mixture p (M i) (A i) z ∂μ = 1 from (h i).mean gn]
    rfl
  have h₁ : ∫ z, best F z ∂μ = evaluate p M A R Z (reward u) := by
    unfold μ
    rw [integral_map g.limit.aemeasurable_limit (best_continuous hc).aestronglyMeasurable]
    rfl
  have h₂ : ∫ z, best G z ∂μ = evaluate p M (attenuate a A) R Z (reward u) := by
    unfold μ
    rw [integral_map g.limit.aemeasurable_limit (best_continuous hd).aestronglyMeasurable]
    rfl
  dsimp only at hh
  change (finMax fun w => ∫ z, F w z ∂μ) ≤ (∫ z, best G z ∂μ) ∧
    (∫ z, best G z ∂μ) ≤ (∫ z, best F z ∂μ) ∧ ((∫ z, best G z ∂μ) = (∫ z, best F z ∂μ) ↔
      (∫ z, best F z ∂μ) = finMax fun w => ∫ z, F w z ∂μ) at hh
  rw [hf, h₁, h₂] at hh
  exact hh

def silence (I : Type*) : Channel I Unit ℝ := ⟨fun _ => ProbDist.uniform⟩

theorem silent_value (s : Channel.Menu I) : Channel.Menu.value (silence I) s =
    reward s.utility 1 := by
  have hu (i : I) : silence I i () = 1 := by simpa using (silence I i).sum_eq_one
  simp [Channel.Menu.value, Channel.optimum_sum, hu, reward]

variable [Nonempty I] [Nonempty Y]

include g h in
theorem uninformative_iff :
    profile p M A R Z ≤ Channel.Menu.value (silence I) ↔
      ∀ i j, (M i).map (A i) = (M j).map (A j) := by
  have hc : Channel.ValueLimit (S := fun _ : ℕ => Unit)
      (fun _ => silence I) atTop (Channel.Menu.value (silence I)) :=
    fun _ => tendsto_const_nhds
  rw [← hc.deficiency_zero_iff (values g h)]
  constructor
  · intro ht i j
    refine (identifies h i j).mp (tendsto_order.mpr
      ⟨fun b hb => .of_forall fun _ => hb.trans_le (tvDist_nonneg _ _), fun b hb => ?_⟩)
    filter_upwards [ht.eventually_lt_const (half_pos hb)] with n hn
    obtain ⟨G, hG⟩ := (Channel.best_simulation (silence I) (experiment D N n)).1
    let r := G.comp (silence I) i
    have hi : tvDist (observations (D i) N n) r < b/2 := (hG i).trans_lt hn
    have hj : tvDist (observations (D j) N n) r < b/2 := (hG j).trans_lt hn
    refine (tvDist_triangle _ r _).trans_lt ?_
    rw [tvDist_symm r]
    exact (add_lt_add hi hj).trans_eq (add_halves _)
  intro he
  refine tendsto_order.mpr ⟨fun b hb => .of_forall fun _ =>
    hb.trans_le Channel.deficiency_nonneg, fun b hb => ?_⟩
  let j := Classical.arbitrary I
  have ht : ∀ᶠ n in atTop, ∀ i, tvDist (observations (D i) N n)
      (observations (D j) N n) < b / 2 := eventually_all.mpr fun i =>
    ((identifies h i j).mpr (he i j)).eventually_lt_const (half_pos hb)
  filter_upwards [ht] with n hn
  refine lt_of_le_of_lt (Channel.simulates_iff_deficiency.mp ?_) (half_lt_self hb)
  let G : Channel Unit (Fin (N n) → Y) ℝ := ⟨fun _ => observations (D j) N n⟩
  refine ⟨G, fun i => ?_⟩
  have hu : G.comp (silence I) i = observations (D j) N n := by
    ext w
    rw [Channel.comp_apply]
    change ∑ k, silence I i k * observations (D j) N n w = _
    rw [← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]
  rw [hu]
  exact (hn i).le

include h in
/-- Full directed comparison of any two critical experiments whose
signals differ by a common contraction. The finite experiments need
not be nested and need not share training data. -/
theorem simulate {N' : ℕ → ℕ} {S' : I → Type*} [∀ i, MeasurableSpace (S' i)]
    {P' : ∀ i, Measure (S' i)} [∀ i, IsProbabilityMeasure (P' i)]
    {D' : ∀ i, ℕ → Source (P' i) Y} (ha : |a| < 1)
    (h' : ∀ i, LocalLaw (D' i) p N' (M i) (attenuate a A i)) :
    Tendsto (fun n => (experiment D N n).deficiency (experiment D' N' n)) atTop (𝓝 0) ∧
      (Tendsto (fun n => (experiment D' N' n).deficiency (experiment D N n)) atTop (𝓝 0) ↔
        ∀ i j, (M i).map (A i) = (M j).map (A j)) := by
  obtain ⟨_, _, _, _, _, g⟩ := null p
  rw [(values g h).deficiency_zero_iff (values g h'),
    (values g h').deficiency_zero_iff (values g h), ← uninformative_iff g h]
  have hr (s : Channel.Menu I) := decision_order g h ha s.utility
  refine ⟨fun s => (hr s).2.1, fun hr' s => ?_, fun he s => ?_⟩
  · rw [silent_value]
    exact ((hr s).2.2.mp (le_antisymm (hr s).2.1 (hr' s))).le
  refine (he s).trans ?_
  rw [silent_value]
  exact (hr s).1

end Rati.SLT.Phase.Panel.Local

namespace Rati.SLT.Phase.Basin.Balanced

open Filter Topology MeasureTheory Real Rati.Learning SingularLearningTheory Panel Panel.Local

variable {I X Y Ω : Type*} [Fintype I] [Nonempty I] [Fintype Y] [Nonempty Y]
  [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {q : Measure X} [IsProbabilityMeasure q] {D : I → Basin q} {Xs : ℕ → Ω → X}
  {P : Measure Ω} [IsProbabilityMeasure P] {b b' : ℕ × Ω → ℝ} {a : I → ℝ}
  {A : ∀ i, (D i).Atlas} {k : ℕ} {N N' : ℕ → ℕ} {d d' : ℝ}

/-- A larger critical budget strictly improves the experiment
of detecting empirical selection. It can simulate the smaller one
asymptotically, and the reverse error converges to a positive cost.
The two budgets may be attained by different panel sizes and
different data-dependent powers. -/
theorem strict_comparison (E : Balanced D Xs P b a) (E' : Balanced D Xs P b' a)
    (K : Channel I Y ℝ) (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) (hb' : ResponseWindow (inProbability P) b')
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hm' : ∀ n, AEMeasurable (fun ω => b' (n, ω)) P)
    (hv : Visible A a K k) (hN : Tendsto N atTop atTop) (hN' : Tendsto N' atTop atTop)
    (hd : Tendsto (fun x => (N x.1 : ℝ) * b x ^ k) (inProbability P) (𝓝 d))
    (hd' : Tendsto (fun x => (N' x.1 : ℝ) * b' x ^ k) (inProbability P) (𝓝 d'))
    (hp : 0 ≤ d') (hlt : d' < d) :
    let high := against (E.report K) (baseline a K) N
    let low := against (E'.report K) (baseline a K) N'
    Tendsto (fun n => (high n).deficiency (low n)) atTop (𝓝 0) ∧
      ∃ r > (0 : ℝ), Tendsto (fun n => (low n).deficiency (high n)) atTop (𝓝 r) := by
  obtain ⟨μ, hμ, H⟩ := chart_law A hiid
  have h := E.critical K H hiid hb hm hv hN hd
  have h' := E'.critical K H hiid hb' hm' hv hN' hd'
  let V (z) := √d • signal A a K k z
  let V' (z) := √d' • signal A a K k z
  let c := √d' / √d
  have ht := sqrt_pos.mpr (hp.trans_lt hlt)
  have hc : |c| < 1 := by
    rw [abs_of_nonneg (show 0 ≤ c from div_nonneg (sqrt_nonneg _) ht.le)]
    exact (div_lt_iff₀ ht).mpr (by rw [one_mul]; exact sqrt_lt_sqrt hp hlt)
  have he : attenuate c (alternative V) = alternative V' := by
    funext i z
    cases i
    · change c • √d • signal A a K k z = √d' • signal A a K k z
      rw [smul_smul, show c * √d = √d' from div_mul_cancel₀ _ ht.ne']
    exact smul_zero c
  have hl (i : Bool) : LocalLaw (versus (E'.report K) (baseline a K) i)
      (baseline a K) N' μ (attenuate c (alternative V) i) := by
    rw [he]
    exact h'.versus_law i
  let J := versus (E.report K) (baseline a K)
  let J' := versus (E'.report K) (baseline a K)
  have hh := simulate (P := fun _ => P) (P' := fun _ => P) (M := fun _ => μ)
    (A := alternative V) (D := J) (D' := J') h.versus_law hc hl
  obtain ⟨_, _, _, _, _, g⟩ := null (baseline a K)
  have hh' := (h'.curve_limit g).deficiency (h.curve_limit g)
  refine ⟨hh.1, _, ?_, hh'⟩
  have hnn := ge_of_tendsto hh' (.of_forall fun _ => Channel.deficiency_nonneg)
  refine hnn.lt_of_ne fun hz => ?_
  have hzero := hh'
  rw [← hz] at hzero
  have hs := (hh.2.mp hzero) false true
  change μ.map V = μ.map (fun _ => (0 : Y → ℝ)) at hs
  have hv' : ∀ᵐ z ∂μ, V z ≠ 0 := (nonzero_signal K H hiid hv).mono fun _ hn =>
    smul_ne_zero ht.ne' hn
  have hnull : μ.map V {0} = 0 := by
    rw [Measure.map_apply_of_aemeasurable h.limit.aemeasurable_limit (measurableSet_singleton _)]
    simpa only [V, ae_iff, not_not, Set.preimage, Set.mem_singleton_iff] using hv'
  rw [hs, Measure.map_apply measurable_const (measurableSet_singleton _)] at hnull
  simp at hnull

end Rati.SLT.Phase.Basin.Balanced
