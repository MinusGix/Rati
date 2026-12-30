/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Joint
import Mathlib.MeasureTheory.Measure.Support

/-!
# Which tied references can appear in posterior reports?

A finite list of distinct references with equal expected loss can have
singular contrast covariance. A reference can win the Gaussian comparison
with positive probability exactly when its log likelihood is a vertex of
the convex hull of the tied log likelihoods, modulo equality almost
everywhere. An interior point can lose to the field even though every
pairwise comparison is fair.

The proof allows degenerate Gaussian measures. It uses their stability
under normalized sums, separation of the support from an open orthant,
and equality of the input and output covariance matrices in Watanabe's
empirical process theorem.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Topology Set Real SingularLearningTheory
open scoped ProbabilityTheory NNReal

namespace Gaussian

section Support

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsGaussian μ] {a b : ℝ} {x y : E}

/-- A centered Gaussian is stable under normalized sums, including
when the measure is supported on a proper subspace. -/
theorem rotation (hc : ∀ f : StrongDual ℝ E, ∫ x, f x ∂μ = 0)
    (hab : a ^ 2 + b ^ 2 = 1) :
    (μ.prod μ).map (fun p => a • p.1 + b • p.2) = μ := by
  have hp (t : ℝ) (f : StrongDual ℝ E) :
      (μ.map (fun x => t • x)).map f = (μ.map f).map (fun y => t * y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, map_smul, smul_eq_mul]
  have hconv : (μ.prod μ).map (fun p => a • p.1 + b • p.2) =
      (μ.map (fun x => a • x)).conv (μ.map (fun x => b • x)) := by
    unfold Measure.conv
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hconv]
  apply Measure.ext_of_charFunDual
  funext f
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_conv_continuousLinearMap f, hp, hp, IsGaussian.map_eq_gaussianReal f,
    hc f, gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal,
    mul_zero, mul_zero, zero_add, ← add_mul]
  have ha : NNReal.mk (a ^ 2) (sq_nonneg a) + NNReal.mk (b ^ 2) (sq_nonneg b) = 1 :=
    NNReal.eq hab
  rw [ha, one_mul]

theorem rotate_mem (hc : ∀ f : StrongDual ℝ E, ∫ x, f x ∂μ = 0)
    (hx : x ∈ μ.support) (hy : y ∈ μ.support) (hab : a ^ 2 + b ^ 2 = 1) :
    a • x + b • y ∈ μ.support := by
  let F : E × E → E := fun p => a • p.1 + b • p.2
  have hf : Continuous F := by unfold F; fun_prop
  rw [Measure.mem_support_iff_forall]
  intro s hs
  obtain ⟨t, ht, ho, he⟩ := mem_nhds_iff.mp hs
  refine lt_of_lt_of_le ?_ (measure_mono ht)
  have hp : F ⁻¹' t ∈ 𝓝 (x, y) := hf.continuousAt (ho.mem_nhds he)
  obtain ⟨U, hu, V, hv, hsub⟩ := mem_nhds_prod_iff.mp hp
  have hpos : 0 < (μ.prod μ) (U ×ˢ V) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hx U hu).ne'
      ((Measure.mem_support_iff_forall _).mp hy V hv).ne'
  have heq : (μ.prod μ).map F = μ := rotation hc hab
  rw [← heq, Measure.map_apply hf.measurable ho.measurableSet]
  exact hpos.trans_le (measure_mono hsub)

private theorem support_add (hc : ∀ f : StrongDual ℝ E, ∫ x, f x ∂μ = 0)
    (hx : x ∈ μ.support) (hy : y ∈ μ.support) : x + y ∈ μ.support := by
  let t := √(1 / 2 : ℝ)
  have ht : t ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have he : t ^ 2 + t ^ 2 = 1 := by linarith
  have h := rotate_mem hc (rotate_mem hc hx hy he) (rotate_mem hc hx hy he) he
  rwa [← add_smul, ← smul_add, smul_smul,
    show (t + t) * t = 1 by nlinarith, one_smul] at h

private theorem zero_mem (hc : ∀ f : StrongDual ℝ E, ∫ x, f x ∂μ = 0) :
    0 ∈ μ.support := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (μ := μ) (NeZero.ne μ)
  have hn : -x ∈ μ.support := by
    simpa using rotate_mem hc hx hx (a := -1) (b := 0) (by norm_num)
  simpa using support_add hc hx hn

private theorem smul_mem (hc : ∀ f : StrongDual ℝ E, ∫ x, f x ∂μ = 0)
    (hx : x ∈ μ.support) (ha : 0 ≤ a) (ha' : a ≤ 1) : a • x ∈ μ.support := by
  have he : a ^ 2 + (√(1 - a ^ 2)) ^ 2 = 1 := by
    rw [sq_sqrt (by nlinarith)]
    ring
  simpa using rotate_mem hc hx (zero_mem hc) he

theorem convex_support (hc : ∀ f : StrongDual ℝ E, ∫ x, f x ∂μ = 0) :
    Convex ℝ μ.support := by
  intro x hx y hy a b ha hb he
  exact support_add hc (smul_mem hc hx ha (by linarith)) (smul_mem hc hy hb (by linarith))

/-- If an open convex region has zero probability, a nonpositive
separating functional can be chosen to vanish almost surely. -/
theorem separate (hc : ∀ f : StrongDual ℝ E, ∫ x, f x ∂μ = 0)
    {S : Set E} (hs : IsOpen S) (hv : Convex ℝ S) (hz : μ S = 0) :
    ∃ f : StrongDual ℝ E, (∀ x ∈ S, f x < 0) ∧ ∀ᵐ x ∂μ, f x = 0 := by
  have hd : Disjoint S μ.support :=
    disjoint_left.mpr fun _ h h' => Measure.subset_compl_support_of_isOpen hs hz h h'
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_open hv hs (convex_support hc) hd
  have hu₀ := hu 0 (zero_mem hc)
  rw [map_zero] at hu₀
  refine ⟨f, fun x hx => (hf x hx).trans_le hu₀, ?_⟩
  have hpos : 0 ≤ᵐ[μ] f := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    change 0 ≤ f x
    by_contra! he
    have hmul (n : ℕ) : n • x ∈ μ.support := by
      induction n with
      | zero => simpa using zero_mem hc
      | succ n ih => rw [succ_nsmul]; exact support_add hc ih hx
    obtain ⟨n, hn⟩ := exists_nat_gt (-u / -f x)
    have hl := (div_lt_iff₀ (neg_pos.mpr he)).mp hn
    have h := hu _ (hmul n)
    rw [map_nsmul, nsmul_eq_mul] at h
    linarith
  exact (integral_eq_zero_iff_of_nonneg_ae hpos (IsGaussian.integrable_dual μ f)).mp (hc f)

end Support

section Orthant

variable {J : Type*} [Fintype J] {μ : Measure (J → ℝ)} [IsGaussian μ]

def orthant (J : Type*) : Set (J → ℝ) := {x | ∀ j, 0 < x j}

omit [Fintype J] in
theorem open_orthant [Finite J] : IsOpen (orthant J) := by
  have he : orthant J = ⋂ j : J, {x : J → ℝ | 0 < x j} := by ext; simp [orthant]
  rw [he]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

omit [Fintype J] in
theorem convex_orthant : Convex ℝ (orthant J) := by
  intro x hx y hy a b ha hb he j
  change 0 < a * x j + b * y j
  rcases ha.eq_or_lt with h | h
  · subst a
    simp only [zero_add] at he
    simpa [he] using hy j
  exact add_pos_of_pos_of_nonneg (mul_pos h (hx j)) (mul_nonneg hb (hy j).le)

private theorem dual_sum [DecidableEq J] (f : StrongDual ℝ (J → ℝ)) (x : J → ℝ) :
    f x = ∑ j, x j * f (Pi.single j 1) := by
  have he : (∑ j : J, x j • (Pi.single j 1 : J → ℝ)) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    f x = f (∑ j : J, x j • (Pi.single j 1 : J → ℝ)) := congrArg f he.symm
    _ = _ := by simp [map_sum]

omit [Fintype J] in
private theorem centered [Finite J] (hc : ∀ j, ∫ x, x j ∂μ = 0)
    (f : StrongDual ℝ (J → ℝ)) : ∫ x, f x ∂μ = 0 := by
  classical
  let _ := Fintype.ofFinite J
  conv_lhs => enter [2, x]; rw [dual_sum f x]
  rw [integral_finsetSum]
  · simp only [integral_mul_const, hc, zero_mul, Finset.sum_const_zero]
  · intro i _
    exact (IsGaussian.integrable_dual μ (ContinuousLinearMap.proj i)).mul_const _

omit [Fintype J] in
/-- If a centered Gaussian hits a cone with positive probability,
it also hits any open convex set reached by scaling every vector of
that cone far enough. No nonsingularity of the covariance is needed. -/
theorem positive_of_scaling [Finite J] (hc : ∀ j, ∫ x, x j ∂μ = 0)
    {A B : Set (J → ℝ)} (hp : μ A ≠ 0) (ho : IsOpen B) (hv : Convex ℝ B)
    (hs : ∀ x ∈ A, ∃ c : ℝ, c • x ∈ B) : μ B ≠ 0 := by
  intro hz
  let := Fintype.ofFinite J
  obtain ⟨f, hf, he⟩ := separate (centered hc) ho hv hz
  apply hp
  refine measure_mono_null ?_ (ae_iff.mp he)
  intro x hx h
  obtain ⟨c, ht⟩ := hs x hx
  have hn := hf _ ht
  change f x = 0 at h
  rw [map_smul, h, smul_zero] at hn
  exact lt_irrefl _ hn

/-- **A Gaussian alternative.** A strictly positive vector occurs with
positive probability unless some nonnegative nonzero combination of
coordinates vanishes almost surely. No full-rank hypothesis. -/
theorem zero_orthant_iff (hc : ∀ j, ∫ x, x j ∂μ = 0) :
    μ (orthant J) = 0 ↔ ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ 0 < ∑ j, w j ∧
      ∀ᵐ x ∂μ, ∑ j, w j * x j = 0 := by
  classical
  constructor
  · intro hz
    obtain ⟨f, hf, hu⟩ := separate (centered hc) open_orthant convex_orthant hz
    refine ⟨fun j => -f (Pi.single j 1), fun j => neg_nonneg.mpr ?_, ?_, ?_⟩
    · let g : ℝ → J → ℝ := fun t => Pi.single j 1 + t • (1 : J → ℝ)
      have ht : Tendsto (f ∘ g) (𝓝[>] 0) (𝓝 (f (Pi.single j 1))) := by
        have hg : Continuous g := by unfold g; fun_prop
        simpa [g] using (f.continuous.comp hg).continuousWithinAt
          (s := Ioi (0 : ℝ)) (x := 0) |>.tendsto
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
      apply (hf (g t) _).le
      intro k
      simp only [g, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        Pi.single_apply, mul_one]
      split <;> linarith
    · have hn := hf 1 fun _ => one_pos
      rw [dual_sum] at hn
      simpa only [Pi.one_apply, one_mul, Finset.sum_neg_distrib, neg_pos] using hn
    · filter_upwards [hu] with x hx
      simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
      rw [dual_sum] at hx
      simpa only [mul_comm] using hx
  · rintro ⟨w, hw, hs, hz⟩
    have hp : ∃ j, 0 < w j := by
      by_contra! h
      exact hs.not_ge (Finset.sum_nonpos fun i _ => h i)
    obtain ⟨j, hj⟩ := hp
    refine measure_mono_null (t := {x | ¬ ∑ i, w i * x i = 0}) ?_ (ae_iff.mp hz)
    intro x hx he
    have h := Finset.single_le_sum (f := fun i => w i * x i)
      (fun i _ => mul_nonneg (hw i) (hx i).le) (Finset.mem_univ j)
    exact (mul_pos hj (hx j)).not_ge (h.trans_eq he)

omit [Fintype J] in
theorem memLp_coordinate [Finite J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → J → ℝ} (hg : IsGaussian (P.map Y)) (hm : AEMeasurable Y P) (j : J) :
    MemLp (fun ω => Y ω j) 2 P := by
  let _ := Fintype.ofFinite J
  exact (IsGaussian.memLp_dual (P.map Y) (ContinuousLinearMap.proj j) 2 (by simp)).comp_of_map hm

private theorem variance_sum_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : J → Ω → ℝ}
    (hy : ∀ i, MemLp (Y i) 2 P) (hc : ∀ i, ∫ ω, Y i ω ∂P = 0) (w : J → ℝ) :
    (∀ᵐ ω ∂P, ∑ i, w i * Y i ω = 0) ↔
      (∑ i, ∑ j, w i * (w j * cov[Y i, Y j; P])) = 0 := by
  let A (i : J) (ω : Ω) := w i * Y i ω
  have hm (i) : MemLp (A i) 2 P := (hy i).const_mul _
  have hs : MemLp (fun ω => ∑ i, A i ω) 2 P := memLp_finsetSum _ fun i _ => hm i
  have he : ∫ ω, ∑ i, A i ω ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ => (hm i).integrable (by norm_num)]
    simp only [A, integral_const_mul, hc, mul_zero, Finset.sum_const_zero]
  have hv : Var[fun ω => ∑ i, A i ω; P] =
      ∑ i, ∑ j, w i * (w j * cov[Y i, Y j; P]) := by
    simp only [variance_fun_sum hm, A, covariance_const_mul_left, covariance_const_mul_right,
      mul_left_comm]
  rw [← hv]
  constructor
  · intro h
    exact (variance_congr (X := fun ω => ∑ i, A i ω) (Y := 0) h).trans (variance_zero P)
  · intro h
    simpa only [he] using ae_eq_integral_of_variance_eq_zero hs h

/-- Exact support of a centered Gaussian in terms of the linear
relations of *any* centered vector with its covariance. Degenerate
coordinates and null observations are allowed. -/
theorem support_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : Measure X} [IsProbabilityMeasure q]
    {Y : Ω → J → ℝ} {f : J → X → ℝ}
    (hg : IsGaussian (P.map Y)) (hm : AEMeasurable Y P)
    (hc : ∀ i, ∫ ω, Y ω i ∂P = 0) (hf : ∀ i, MemLp (f i) 2 q)
    (hf₀ : ∀ i, ∫ x, f i x ∂q = 0)
    (hv : ∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; P] = cov[f i, f j; q]) (z : J → ℝ) :
    z ∈ (P.map Y).support ↔ ∀ w : J → ℝ, (∀ᵐ x ∂q, ∑ i, w i * f i x = 0) →
      ∑ i, w i * z i = 0 := by
  classical
  have he (j : J) : ∫ y, y j ∂P.map Y = 0 := by
    rw [integral_map hm (measurable_pi_apply j).aestronglyMeasurable]
    exact hc j
  have ht (w : J → ℝ) :
      (∀ᵐ y ∂P.map Y, ∑ i, w i * y i = 0) ↔ ∀ᵐ x ∂q, ∑ i, w i * f i x = 0 := by
    have hm' : MeasurableSet {x : J → ℝ | ∑ i, w i * x i = 0} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    rw [ae_map_iff hm hm', variance_sum_zero (memLp_coordinate hg hm) hc,
      variance_sum_zero hf hf₀]
    simp only [hv]
  constructor
  · intro hz w hw
    exact Measure.support_subset_of_isClosed
      (t := {y : J → ℝ | ∑ i, w i * y i = 0})
      (isClosed_eq (by fun_prop) continuous_const) ((ht w).mpr hw) hz
  rw [Measure.mem_support_iff_forall]
  intro hz U hu
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp hu
  refine lt_of_lt_of_le ?_ (measure_mono hh)
  by_contra! hn
  obtain ⟨g,hg',hu'⟩ := separate (centered he) Metric.isOpen_ball
    (convex_ball z ε) (nonpos_iff_eq_zero.mp hn)
  let w (j : J) := g (Pi.single j 1)
  have hd (y : J → ℝ) : ∑ j, w j * y j = g y := by
    rw [dual_sum g y]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hx := hz w ((ht w).mp (hu'.mono fun y hy => (hd y).trans hy))
  exact (hg' z (Metric.mem_ball_self hε)).ne ((hd z).symm.trans hx)

/-- The orthant test only uses linear relations. Hence the Gaussian can
be replaced in the test by any centered data vector of the same covariance. -/
theorem orthant_pos_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : Measure X} [IsProbabilityMeasure q]
    {Y : Ω → J → ℝ} {f : J → X → ℝ}
    (hg : IsGaussian (P.map Y)) (hm : AEMeasurable Y P)
    (hc : ∀ i, ∫ ω, Y ω i ∂P = 0) (hf : ∀ i, MemLp (f i) 2 q)
    (hf₀ : ∀ i, ∫ x, f i x ∂q = 0)
    (hv : ∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; P] = cov[f i, f j; q]) :
    0 < P.real {ω | ∀ i, 0 < Y ω i} ↔
      ¬ ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ 0 < ∑ j, w j ∧
        ∀ᵐ x ∂q, ∑ i, w i * f i x = 0 := by
  have he (j : J) : ∫ y, y j ∂P.map Y = 0 := by
    rw [integral_map hm (measurable_pi_apply j).aestronglyMeasurable]
    exact hc j
  have he' : {ω | ∀ i, 0 < Y ω i} = Y ⁻¹' orthant J := rfl
  rw [measureReal_def, he', ← Measure.map_apply_of_aemeasurable hm open_orthant.measurableSet,
    ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _), pos_iff_ne_zero, ne_eq,
    zero_orthant_iff he]
  apply not_congr
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hm' : MeasurableSet {x : J → ℝ | ∑ i, w i * x i = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [ae_map_iff hm hm', variance_sum_zero (memLp_coordinate hg hm) hc,
    variance_sum_zero hf hf₀]
  simp only [hv]

end Orthant

end Gaussian

namespace Basin

variable {X Ω Ω' I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Fintype I] {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X} {β : ℝ}
  {D : I → Basin q} {a : I} {Z : Ω' → I → ℝ}

omit [IsProbabilityMeasure q] in
theorem Joint.isGaussian (h : Joint D a β Xs P Z Q) : IsGaussian (Q.map Z) := by
  let e := Fintype.equivFin I
  let L := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) e.symm).symm
  apply (isGaussian_map_equiv_iff L).mp
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
    h.limit.aemeasurable_limit]
  exact h.gaussian _ e.symm

omit [IsProbabilityMeasure q] in
/-- The Gaussian vector of advantages over the distinct tied models. -/
private theorem Joint.gaussian_differences (h : Joint D a β Xs P Z Q) (i : I) :
    IsGaussian (Q.map (fun ω (j : ↥(rivals D i)) => Z ω i - Z ω j)) := by
  let f : (I → ℝ) →L[ℝ] (↥(rivals D i) → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j.val
  have := h.isGaussian
  change IsGaussian (Q.map (f ∘ Z))
  rw [← AEMeasurable.map_map_of_aemeasurable f.continuous.measurable.aemeasurable
    h.limit.aemeasurable_limit]
  infer_instance

/-- A vertex of the finite family of equal-loss log likelihoods in
the space of functions modulo `q`-almost-sure equality. Identical
references have already been removed from `rivals`. -/
def Vertex (D : I → Basin q) (i : I) : Prop :=
  ¬ ∃ w : ↥(rivals D i) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    ∀ᵐ x ∂q, (D i).reference x = ∑ j, w j * (D j).reference x

omit [IsProbabilityMeasure q] in
/-- A mixture on the *log* scale between two other tied references
is invisible, regardless of the learning coefficient. -/
theorem not_vertex_of_segment {i j k : I} (hj : j ∈ rivals D i) (hk : k ∈ rivals D i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ᵐ x ∂q, (D i).reference x = t * (D j).reference x +
      (1 - t) * (D k).reference x) : ¬ Vertex D i := by
  classical
  let a : ↥(rivals D i) := ⟨j, hj⟩
  let b : ↥(rivals D i) := ⟨k, hk⟩
  intro h
  apply h
  refine ⟨fun v => (if v = a then t else 0) + (if v = b then 1 - t else 0), ?_, ?_, ?_⟩
  · intro v
    exact add_nonneg (ite_nonneg ht.1 le_rfl) (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl)
  · simp [Finset.sum_add_distrib]
  filter_upwards [he] with x hx
  simpa [add_mul, ite_mul, Finset.sum_add_distrib, a, b] using hx

omit [IsProbabilityMeasure q] in
theorem vertex_iff (D : I → Basin q) (i : I) :
    Vertex D i ↔ ¬ ∃ w : ↥(rivals D i) → ℝ, (∀ j, 0 ≤ w j) ∧ 0 < ∑ j, w j ∧
      ∀ᵐ x ∂q, ∑ j, w j * (D i).contrast (D j) x = 0 := by
  unfold Vertex
  apply not_congr
  constructor
  · rintro ⟨w, hw, hsum, he⟩
    refine ⟨w, hw, hsum.symm ▸ one_pos, ?_⟩
    filter_upwards [he] with x hx
    simp only [contrast, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum, one_mul, hx, sub_self]
  · rintro ⟨w, hw, hsum, he⟩
    let t := ∑ j, w j
    have ht : 0 < t := hsum
    refine ⟨fun j => w j / t, fun j => div_nonneg (hw j) ht.le, ?_, ?_⟩
    · rw [← Finset.sum_div]
      exact div_self ht.ne'
    filter_upwards [he] with x hx
    simp only [contrast, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hx
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [eq_div_iff ht.ne', mul_comm]
    exact sub_eq_zero.mp hx

/-- The Gaussian criterion contains no unknown nuisance law. Positive
probability of beating all distinct tied competitors is equivalent to
being a vertex of their log-likelihood geometry. -/
theorem Joint.chance_pos_iff (h : Joint D a β Xs P Z Q)
    (hint : ∀ j, Integrable (D j).reference q)
    (h₂ : ∀ j, MemLp ((D j).contrast (D a)) 2 q) (i : I) :
    0 < chance D Z Q i ↔ Vertex D i := by
  let J := ↥(rivals D i)
  let Y (ω : Ω') (j : J) := Z ω i - Z ω j
  let f (j : J) := (D i).contrast (D j)
  have hZ (k : I) := Gaussian.memLp_coordinate h.isGaussian h.limit.aemeasurable_limit k
  have hm : AEMeasurable Y Q :=
    AEMeasurable.of_eval fun j => (hZ i).aemeasurable.sub (hZ j.val).aemeasurable
  have hc (j : J) : ∫ ω, Y ω j ∂Q = 0 := by
    unfold Y
    rw [integral_sub ((hZ i).integrable (by norm_num)) ((hZ j.val).integrable (by norm_num)),
      h.centered, h.centered, sub_self]
  have hf (j : J) : MemLp (f j) 2 q := contrast_memLp D a i j h₂
  have hf₀ (j : J) : ∫ x, f j x ∂q = 0 := by
    unfold f
    rw [contrast_mean _ _ (hint i) (hint j.val),
      (mem_rivals i j.val).mp j.property |>.1, sub_self]
  have hv (j k : J) :
      cov[fun ω => Y ω j, fun ω => Y ω k; Q] = cov[f j, f k; q] := by
    have he (v : J) : f v =
        fun x => (D i).contrast (D a) x - (D v).contrast (D a) x := by
      ext x
      simp only [f, contrast, Pi.sub_apply, sub_sub_sub_cancel_right]
    unfold Y
    rw [covariance_fun_sub_fun_sub (hZ i) (hZ j.val) (hZ i) (hZ k.val), he, he,
      covariance_fun_sub_fun_sub (h₂ i) (h₂ j.val) (h₂ i) (h₂ k.val)]
    simp only [h.covariance]
  have he : Z ⁻¹' region D i = {ω | ∀ j : J, 0 < Y ω j} := by
    ext ω
    simp only [region, mem_preimage, mem_ofPred_eq, J, Subtype.forall, Y, sub_pos]
  rw [vertex_iff, chance, he]
  exact Gaussian.orthant_pos_iff (h.gaussian_differences i) hm hc hf hf₀ hv

/-- A visible basin must minimize loss globally, be undominated among
basins with the same reference, and have a vertex reference. -/
def Visible (D : I → Basin q) (i : I) : Prop :=
  (∀ j, ¬ (D j).Wins (D i)) ∧ Vertex D i

omit [IsProbabilityMeasure q] in
theorem visible_iff (D : I → Basin q) (i : I) :
    Visible D i ↔ (∀ j, (D i).loss ≤ (D j).loss) ∧ Vertex D i ∧
      ∀ j, (D i).loss = (D j).loss → (D i).reference =ᵐ[q] (D j).reference →
        (D i).lam < (D j).lam ∨ (D i).lam = (D j).lam ∧ (D j).m ≤ (D i).m := by
  constructor
  · rintro ⟨hw, hv⟩
    refine ⟨fun j => le_of_not_gt fun hl => hw j (.inl hl), hv, fun j he hr => ?_⟩
    rcases lt_trichotomy (D i).lam (D j).lam with hl | hl | hl
    · exact .inl hl
    · exact .inr ⟨hl, le_of_not_gt fun hm => hw j
        (.inr ⟨he.symm, hr.symm, .inr ⟨hl.symm, hm⟩⟩)⟩
    · exact (hw j (.inr ⟨he.symm, hr.symm, .inl hl⟩)).elim
  · rintro ⟨hl, hv, hm⟩
    refine ⟨fun j h => ?_, hv⟩
    rcases h with h | ⟨he, hr, h⟩
    · exact (hl j).not_gt h
    rcases hm j he.symm hr.symm with ht | ⟨ht, hm⟩
    · exact ht.not_ge (h.elim le_of_lt (fun h => h.1.le))
    exact hm.not_gt (h.resolve_left ht.symm.not_lt).2

/-- Remove the auxiliary Gaussian probability space entirely from the
support computation, including for degenerate contrast covariance. -/
theorem Joint.visible_support [Nonempty I] (h : Joint D a β Xs P Z Q) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hr : ∀ i, Tight P ((D i).residual β Xs)) :
    SupportLaw P (energies D β Xs) (Visible D) := by
  have he : Active D Z Q = Visible D := by
    funext i
    simp only [Active, Visible, h.chance_pos_iff hint h₂]
  rw [← he]
  exact h.supportLaw hβ hiid hint hr

end Basin

end Rati.SLT.Phase
