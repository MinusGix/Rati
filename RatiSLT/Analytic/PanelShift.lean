/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PanelRisk

/-!
# Recovering a local signal law from hidden panels

The likelihood experiment is exactly an additive Gaussian experiment.
The noise can be degenerate and the latent shift need have no moments.
In particular two local laws are asymptotically indistinguishable if
and only if their random shifts have the same distribution.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Local

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function Frequencies
open Rati.Learning
open scoped BoundedContinuousFunction

variable {Ω Ω' α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {R : Measure α} [IsProbabilityMeasure R] [Fintype Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] {p : ProbDist Y ℝ} {u : Y → ℝ} {Z : α → Y → ℝ}

/-- Convert the doubled fluctuations of the process CLT to
centered counts divided by the square root of sample size. -/
def counts (Z : α → Y → ℝ) (x : α) : Y → ℝ := (2 : ℝ)⁻¹ • Z x

def weight (R : Measure α) (b : α → ℝ) := R.withDensity fun x => ENNReal.ofReal (b x)

omit [IsProbabilityMeasure R] in
theorem weight_probability {b : α → ℝ} (hi : Integrable b R) (hp : ∀ x, 0 ≤ b x)
    (he : ∫ x, b x ∂R = 1) : IsProbabilityMeasure (weight R b) where
  measure_univ := by
    rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hp), he, ENNReal.ofReal_one]

omit [IsProbabilityMeasure R] in
theorem weight_integral {b : α → ℝ} (hm : AEMeasurable b R) (hp : ∀ x, 0 ≤ b x)
    (f : α → ℝ) :
    ∫ x, f x ∂weight R b = ∫ x, b x * f x ∂R := by
  rw [weight, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

omit [MeasurableSingletonClass Y] in
theorem counts_measurable (g : Null p R Z) : AEMeasurable (counts Z) R :=
  g.limit.aemeasurable_limit.const_smul ((2 : ℝ)⁻¹)

theorem shift_variance (hu : u ∈ tangent p.toPMF.toMeasure) (a : Y → ℝ) (t : ℝ) :
    Var[direction p u + t • a; p.toPMF.toMeasure] =
      Var[direction p u; p.toPMF.toMeasure] + t^2 * Var[a; p.toPMF.toMeasure] +
        2 * t * ∑ i, u i * a i := by
  have he : ∫ y, (direction p u + t • a) y ∂p.toPMF.toMeasure =
      t * ∫ y, a y ∂p.toPMF.toMeasure := by
    rw [integral_add' Integrable.of_finite Integrable.of_finite, center_direction hu, zero_add]
    exact integral_const_mul _ _
  rw [variance_eq_sub (Walk.finite_lp _ _), variance_eq_sub (Walk.finite_lp _ _),
    variance_eq_sub (Walk.finite_lp _ _), he, center_direction hu]
  have hi : ∫ y, ((direction p u + t • a)^2) y ∂p.toPMF.toMeasure =
      (∫ y, (direction p u ^ 2) y ∂p.toPMF.toMeasure) +
      t^2 * (∫ y, (a ^ 2) y ∂p.toPMF.toMeasure) + 2 * t * ∑ i, u i * a i := by
    simp only [ProbDist.integral_toPMF, ProbDist.expect, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, direction]
    by_cases hp : p y = 0
    · have hy := hu.2 y (by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ProbDist.toPMF_apply,
          hp, ENNReal.ofReal_zero])
      simp [hp, hy]
    field_simp
    ring
  rw [hi]
  ring

theorem tilted_mgf (g : Null p R Z) (hu : u ∈ tangent p.toPMF.toMeasure) (a : Y → ℝ) :
    mgf (fun x => pairing (Z x) a) (weight R (fun x => gaussian p (Z x) u)) =
    mgf (fun x => pairing (Z x) a + ∑ i, u i * a i) R := by
  funext t
  rw [mgf_add_const, mgf_gaussianReal (projection g a)]
  have he := mgf_gaussianReal (projection g (direction p u + t • a)) 1
  simp only [mgf, one_mul, mul_one, one_pow, zero_add,
    Real.coe_toNNReal _ (variance_nonneg _ _)] at he
  have hm : AEMeasurable (fun x => gaussian p (Z x) u) R :=
    (integrable_gaussian g hu).aemeasurable
  rw [mgf, weight_integral hm (fun _ => (exp_pos _).le)]
  have hf (x) : gaussian p (Z x) u * exp (t * pairing (Z x) a) =
      exp (pairing (Z x) (direction p u + t • a)) /
        exp (Var[direction p u; p.toPMF.toMeasure] / 2) := by
    rw [gaussian_eq hu, ← exp_add, ← exp_sub]
    congr 1
    simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm _ t, ← Finset.mul_sum]
    ring
  simp_rw [hf]
  rw [integral_div, he, shift_variance hu, ← exp_sub, ← exp_add,
    Real.coe_toNNReal _ (variance_nonneg _ _)]
  congr 1
  ring

theorem tilt_projection (g : Null p R Z) (hu : u ∈ tangent p.toPMF.toMeasure) (a : Y → ℝ) :
    (weight R (fun x => gaussian p (Z x) u)).map (fun x => pairing (Z x) a) =
    R.map (fun x => pairing (Z x) a + ∑ i, u i * a i) := by
  let W := weight R (fun x => gaussian p (Z x) u)
  have : IsProbabilityMeasure W :=
    weight_probability (integrable_gaussian g hu) (fun _ => (exp_pos _).le) (gaussian_mean g hu)
  have hm := (projection g a).aemeasurable
  have hm' : AEMeasurable (fun x => pairing (Z x) a) W :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  refine Measure.ext_of_complexMGF_eq hm' (hm.add_const _) ?_
  have he : integrableExpSet (fun x => pairing (Z x) a) W = univ := by
    refine eq_univ_of_forall fun t => mgf_pos_iff.mp ?_
    unfold W
    rw [tilted_mgf g hu, mgf_add_const, mgf_gaussianReal (projection g a)]
    positivity
  refine funext fun z => eqOn_complexMGF_of_mgf (tilted_mgf g hu a) ?_
  change z.re ∈ interior (integrableExpSet (fun x => pairing (Z x) a) W)
  rw [he, interior_univ]
  trivial

/-- Finite-dimensional Cameron–Martin identity on the observable
tangent space, including structural zeros and deterministic rows. -/
theorem tilt (g : Null p R Z) (hu : u ∈ tangent p.toPMF.toMeasure) :
    (weight R (fun x => gaussian p (Z x) u)).map (counts Z) =
      R.map (fun x => counts Z x + u) := by
  classical
  let W := weight R (fun x => gaussian p (Z x) u)
  have : IsProbabilityMeasure W :=
    weight_probability (integrable_gaussian g hu) (fun _ => (exp_pos _).le) (gaussian_mean g hu)
  have hm : AEMeasurable (counts Z) W :=
    (counts_measurable g).mono_ac (withDensity_absolutelyContinuous _ _)
  change W.map (counts Z) = _
  apply Measure.ext_of_charFunDual
  funext L
  let a (i : Y) := L (Pi.single i 1)
  have he (x) : L (counts Z x) = pairing (Z x) a := by
    rw [counts, map_smul, smul_eq_mul, Gaussian.dual_sum L (Z x)]
    simp [pairing, a, div_eq_mul_inv, mul_comm]
  have hf : W.map (L ∘ counts Z) = R.map (L ∘ (fun x => counts Z x + u)) := by
    have hs := tilt_projection g hu a
    have ha : L u = ∑ i, u i * a i := Gaussian.dual_sum _ _
    simpa only [comp_def, map_add, he, ha] using hs
  have hl : (W.map (counts Z)).map L = (R.map (fun x => counts Z x + u)).map L := by
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm,
      AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
        ((counts_measurable g).add_const _), hf]
  simpa only [charFun_map_eq_charFunDual_smul, one_smul] using
    congrArg (fun μ => charFun μ 1) hl

/-! ## Mixtures of shifts -/

variable {V : Ω' → Y → ℝ} {N : ℕ → ℕ} {D : ℕ → Source P Y}

def shifted (Z : α → Y → ℝ) (V : Ω' → Y → ℝ) (z : α × Ω') := counts Z z.1 + V z.2

omit [MeasurableSingletonClass Y] [IsProbabilityMeasure Q] in
theorem shifted_measurable (g : Null p R Z) (hv : AEMeasurable V Q) :
    AEMeasurable (shifted Z V) (R.prod Q) :=
  ((counts_measurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
    (hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

theorem tilt_test (g : Null p R Z) (hu : u ∈ tangent p.toPMF.toMeasure)
    (f : (Y → ℝ) →ᵇ ℝ) :
    ∫ x, gaussian p (Z x) u * f (counts Z x) ∂R = ∫ x, f (counts Z x + u) ∂R := by
  let b (x) := gaussian p (Z x) u
  have hm : AEMeasurable (counts Z) (weight R b) :=
    (counts_measurable g).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← weight_integral (integrable_gaussian g hu).aemeasurable (fun _ => (exp_pos _).le)
      (fun x => f (counts Z x)),
    ← integral_map hm f.continuous.aestronglyMeasurable,
    tilt g hu, integral_map ((counts_measurable g).add_const u) f.continuous.aestronglyMeasurable]

theorem LocalLaw.test (h : LocalLaw D p N Q V) (g : Null p R Z) (f : (Y → ℝ) →ᵇ ℝ) :
    ∫ x, mixture p Q V (Z x) * f (counts Z x) ∂R =
      ∫ z, f (shifted Z V z) ∂R.prod Q := by
  have hm : AEMeasurable (fun z : α × Ω' => f (counts Z z.1)) (R.prod Q) :=
    f.continuous.measurable.comp_aemeasurable
      ((counts_measurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hi : Integrable (fun z : α × Ω' => gaussian p (Z z.1) (V z.2) * f (counts Z z.1))
      (R.prod Q) :=
    (h.joint_integrable g).mul_bdd hm.aestronglyMeasurable
      (.of_forall fun _ => f.norm_coe_le_norm _)
  have hj : Integrable (fun z => f (shifted Z V z)) (R.prod Q) :=
    .of_bound ((f.continuous.measurable.comp_aemeasurable
      (shifted_measurable g h.limit.aemeasurable_limit)).aestronglyMeasurable)
      ‖f‖ (.of_forall fun _ => f.norm_coe_le_norm _)
  unfold mixture
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi, integral_prod_symm _ hj]
  exact integral_congr_ae (h.tangent_ae.mono fun _ hu => tilt_test g hu f)

/-- The limit experiment has two equivalent descriptions. One
can reweight the same Gaussian noise by the likelihood, or add
the independent local displacement. -/
theorem LocalLaw.convolution (h : LocalLaw D p N Q V) (g : Null p R Z) :
    (weight R (mixture p Q V ∘ Z)).map (counts Z) = (R.prod Q).map (shifted Z V) := by
  have : IsProbabilityMeasure (weight R (mixture p Q V ∘ Z)) :=
    weight_probability (h.integrable g) (fun _ => mixture_nonneg _ _ _ _) (h.mean g)
  have hm : AEMeasurable (counts Z) (weight R (mixture p Q V ∘ Z)) :=
    (counts_measurable g).mono_ac (withDensity_absolutelyContinuous _ _)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hm f.continuous.aestronglyMeasurable,
    integral_map (shifted_measurable g h.limit.aemeasurable_limit)
      f.continuous.aestronglyMeasurable,
    weight_integral ((mixture_measurable p h.limit.aemeasurable_limit).comp_aemeasurable
      g.limit.aemeasurable_limit) (fun _ => mixture_nonneg p Q V _)]
  exact h.test g f

omit [MeasurableSingletonClass Y] in
theorem shifted_char (g : Null p R Z) (hv : AEMeasurable V Q) (L : StrongDual ℝ (Y → ℝ)) :
    charFunDual ((R.prod Q).map (shifted Z V)) L =
      charFunDual (R.map (counts Z)) L * charFunDual (Q.map V) L := by
  let f (x) := Complex.exp ((L x : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  change ∫ z, f z ∂(R.prod Q).map (shifted Z V) =
    (∫ x, f x ∂R.map (counts Z)) * ∫ v, f v ∂Q.map V
  rw [integral_map (shifted_measurable g hv) hf.aestronglyMeasurable,
    integral_map (counts_measurable g) hf.aestronglyMeasurable,
    integral_map hv hf.aestronglyMeasurable,
    ← integral_prod_mul (fun x => f (counts Z x)) (fun v => f (V v))]
  exact integral_congr_ae (.of_forall fun z => by
    simp only [f, shifted, map_add, Complex.ofReal_add, add_mul, Complex.exp_add])

omit [MeasurableSingletonClass Y] in
theorem noise_char_ne (g : Null p R Z) (L : StrongDual ℝ (Y → ℝ)) :
    charFunDual (R.map (counts Z)) L ≠ 0 := by
  have := g.gaussian
  suffices charFunDual (R.map (counts Z)) L = charFunDual (R.map Z) ((2 : ℝ)⁻¹ • L) by
    rw [this, IsGaussian.charFunDual_eq]
    exact Complex.exp_ne_zero _
  simp only [charFunDual_apply]
  rw [integral_map (counts_measurable g) (show AEStronglyMeasurable
        (fun x => Complex.exp ((L x : ℂ) * Complex.I)) (R.map (counts Z)) from by fun_prop),
      integral_map g.limit.aemeasurable_limit (show AEStronglyMeasurable
        (fun x => Complex.exp ((((2 : ℝ)⁻¹ • L) x : ℂ) * Complex.I)) (R.map Z) from by fun_prop)]
  simp only [counts, map_smul, smul_apply]

variable {Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
  {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {Q₂ : Measure Ω₃} [IsProbabilityMeasure Q₂]
  {V₂ : Ω₃ → Y → ℝ} {D₂ : ℕ → Source P₂ Y}

theorem mixture_eq_iff (g : Null p R Z) (h : LocalLaw D p N Q V)
    (h₂ : LocalLaw D₂ p N Q₂ V₂) :
    (mixture p Q V ∘ Z) =ᵐ[R] mixture p Q₂ V₂ ∘ Z ↔ Q.map V = Q₂.map V₂ := by
  constructor
  · intro he
    have hw : weight R (mixture p Q V ∘ Z) = weight R (mixture p Q₂ V₂ ∘ Z) :=
      withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx)
    have hv : (R.prod Q).map (shifted Z V) = (R.prod Q₂).map (shifted Z V₂) := by
      rw [← h.convolution g, ← h₂.convolution g, hw]
    apply Measure.ext_of_charFunDual
    funext L
    apply mul_left_cancel₀ (noise_char_ne g L)
    rw [← shifted_char g h.limit.aemeasurable_limit, ← shifted_char g h₂.limit.aemeasurable_limit,
      hv]
  intro he
  refine .of_forall fun x => ?_
  simp only [comp_apply, mixture]
  rw [← integral_map h.limit.aemeasurable_limit (gaussian_at p (Z x)).aestronglyMeasurable,
    ← integral_map h₂.limit.aemeasurable_limit (gaussian_at p (Z x)).aestronglyMeasurable, he]

/-! ## The actual count experiment -/

def sampleCounts (p : ProbDist Y ℝ) (m : ℕ) (w : Fin m → Y) :=
  counts (histogram p) w

theorem LocalLaw.noise_joint (h : LocalLaw D p N Q V) (g : Null p R Z) :
    TendstoInDistribution (fun n ω =>
        (noise p (N n) ω, average p P (shifts D p N) N n (noise p (N n) ω)))
      atTop (fun x => (Z x, mixture p Q V (Z x))) (fun _ => nullLaw p) R := by
  let F (n) (z) := (z, average p P (shifts D p N) N n z)
  let G (z) := (z, mixture p Q V z)
  refine moving_map (C := univ) (g := F) (G := G) (noise_limit g h.grows)
    (fun _ => .of_forall fun _ => trivial)
    (fun n => measurable_id.prodMk (average_measurable _ h.limit.forall_aemeasurable _ _))
    (g.limit.aemeasurable_limit.prodMk (h.integrable g).aemeasurable) ?_
  refine .of_forall fun x => ?_
  rw [nhdsWithin_univ]
  exact tendsto_snd.prodMk_nhds (mixture_limit p h.limit h.grows _)

theorem LocalLaw.count_test (h : LocalLaw D p N Q V) (g : Null p R Z)
    (f : (Y → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => (observations D N n).expect (fun w => f (sampleCounts p (N n) w))) atTop
      (𝓝 (∫ z, f (shifted Z V z) ∂R.prod Q)) := by
  let b (z : (Y → ℝ) × ℝ) := ‖f‖ * z.2
  let F (z : (Y → ℝ) × ℝ) := z.2 * f ((2 : ℝ)⁻¹ • z.1)
  have hb : Continuous b := by unfold b; fun_prop
  have hc : Continuous F := by unfold F; fun_prop
  have hF (z : Y → ℝ) (w : ℝ) (hw : 0 ≤ w) : |F (z, w)| ≤ b (z, w) := by
    dsimp only [F, b]
    rw [abs_mul, abs_of_nonneg hw, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) hw
  have hn : ∀ᶠ n in atTop, ∫ ω,
      ‖f‖ * average p P (shifts D p N) N n (noise p (N n) ω) ∂nullLaw p = ‖f‖ := by
    filter_upwards [finite_mean h] with n hn
    rw [integral_const_mul, hn, mul_one]
  have he : ∫ x, ‖f‖ * mixture p Q V (Z x) ∂R = ‖f‖ := by
    rw [integral_const_mul, h.mean g, mul_one]
  have ht := enveloped (h.noise_joint g) hc hb
    (fun n => (finite_integrable p D N n).const_mul ‖f‖) ((h.integrable g).const_mul ‖f‖)
    (fun _ _ => hF _ _ (integral_nonneg fun _ => (exp_pos _).le))
    (fun _ => hF _ _ (mixture_nonneg _ _ _ _)) hn he
  rw [← h.test g f]
  refine ht.congr' ?_
  filter_upwards [marginal h] with n hn
  unfold noise
  rw [← word_expect p (N n) (fun w => F (histogram p w,
    average p P (shifts D p N) N n (histogram p w)))]
  simp only [ProbDist.expect, hn, F, sampleCounts, counts, mul_assoc]

/-- Weak convergence of the centered histogram *under the
alternative*, with independent Gaussian and signal summands. -/
theorem LocalLaw.observed (h : LocalLaw D p N Q V) (g : Null p R Z) :
    TendstoInDistribution (fun n => sampleCounts p (N n)) atTop (shifted Z V)
      (fun n => (observations D N n).toPMF.toMeasure) (R.prod Q) := by
  have hm (n) : Measurable (sampleCounts p (N n)) := measurable_of_countable _
  have hj := shifted_measurable g h.limit.aemeasurable_limit
  refine ⟨fun n => (hm n).aemeasurable, hj,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_⟩
  change Tendsto (fun n => ∫ x, f x ∂(observations D N n).toPMF.toMeasure.map
    (sampleCounts p (N n))) atTop (𝓝 (∫ x, f x ∂(R.prod Q).map (shifted Z V)))
  rw [integral_map hj f.continuous.aestronglyMeasurable]
  refine (h.count_test g f).congr fun n => ?_
  rw [integral_map (hm n).aemeasurable f.continuous.aestronglyMeasurable, ProbDist.integral_toPMF]

/-- Exact zero-information criterion for any two hypotheses with the
same baseline. Equality is in law, even for unrelated latent spaces. -/
theorem identifies {I : Type*} [Finite I] {T S : I → Type*}
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (S i)]
    {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
    {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
    {A : ∀ i, T i → Y → ℝ} {D : ∀ i, ℕ → Source (P i) Y}
    (h : ∀ i, LocalLaw (D i) p N (M i) (A i)) (i j : I) :
    Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n)) atTop
      (𝓝 0) ↔ (M i).map (A i) = (M j).map (A j) := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨_, _, _, _, _, g⟩ := null p
  exact (variation_zero_iff g h i j).trans (mixture_eq_iff g (h i) (h j))

end Rati.SLT.Phase.Panel.Local
