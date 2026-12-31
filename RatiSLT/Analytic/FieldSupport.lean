/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LocalSupport
import RatiSLT.Analytic.Poles
import RatiSLT.Analytic.WBICLaw

/-!
# Empirical chart fields under common Lipschitz bounds

Whole-chart control of the resolved empirical process upgrades the
chart CLT. A statistic need only be continuous on each Lipschitz ball.
This applies to every coefficient of the principal part, including
signed coefficients below the leading pole.

Closed identities hold on the Gaussian field iff they hold on all
finite linear combinations of innovations from one conull set. When
they hold they are exact for the empirical fields at each sample size.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory Function
open scoped ENNReal

namespace Radial.Lip

variable {d : ℕ} {K φ : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
  {R : ResolutionAtlas K φ W} {M N : ℝ} {a b : R.ChartFunctions}

theorem zero (R : ResolutionAtlas K φ W) : Lip R 0 0 :=
  ⟨le_rfl, by simp, by simp⟩

theorem add (ha : Lip R M a) (hb : Lip R N b) : Lip R (M+N) (a+b) where
  nonneg := add_nonneg ha.nonneg hb.nonneg
  norm α := (norm_add_le _ _).trans (add_le_add (ha.norm α) (hb.norm α))
  dist α u v := by
    simp only [Pi.add_apply, ContinuousMap.add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ha.dist _ _ _) (hb.dist _ _ _))

theorem smul (ha : Lip R M a) (c : ℝ) : Lip R (|c| * M) (c • a) where
  nonneg := mul_nonneg (abs_nonneg c) ha.nonneg
  norm α := by
    rw [Pi.smul_apply, norm_smul, norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha.norm α) (abs_nonneg c)
  dist α u v := by
    simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha.dist _ _ _) (abs_nonneg c)

theorem convex (R : ResolutionAtlas K φ W) (M : ℝ) :
    Convex ℝ {a | Lip R M a} := by
  intro a ha b hb c d hc hd h
  have hv := add (smul ha c) (smul hb d)
  rwa [abs_of_nonneg hc, abs_of_nonneg hd, ← add_mul, h, one_mul] at hv

end Radial.Lip

namespace Radial

open LogPolynomial

variable {d : ℕ} {K φ : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
  (R : ResolutionAtlas K φ W) {p M N : ℝ} {a b : R.ChartFunctions}

private theorem fits_lift (hp : 0 ≤ p) (h : Lip R M a) :
    Fits R.mult (fun s => lift R p s a) (coeff R.mult (fun s => lift R p s a)) :=
  (log_expansion R hp continuous_subtype_val h.nonneg
    (fun x : {a | Lip R M a} => x.2)).canonical.2.eval (fun _ => ⟨a, h⟩)

private theorem lift_smul (p s : ℝ) (a : R.ChartFunctions) (c : ℝ) :
    lift R p s (c • a) = c * lift R p s a := by
  rw [lift, lift, mul_left_comm c, Finset.mul_sum _ _ c]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [ResolutionAtlas.chartRadialInsertion, ResolutionAtlas.chartRadialInsertion,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [Pi.smul_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

private theorem lift_add (hp : 0 ≤ p) (s : ℝ) (a b : R.ChartFunctions) :
    lift R p s (a+b) = lift R p s a + lift R p s b := by
  rw [lift, lift, lift, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [ResolutionAtlas.chartRadialInsertion, ResolutionAtlas.chartRadialInsertion,
    ResolutionAtlas.chartRadialInsertion,
    ← integral_add (R.integrable_chartRadialInsertion α 1 (exp s) hp 0 _)
      (R.integrable_chartRadialInsertion α 1 (exp s) hp 0 _)]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [Pi.add_apply, ContinuousMap.mul_apply, ContinuousMap.add_apply, mul_add]

theorem pole_smul (hp : 0 ≤ p) (ha : Lip R M a) (r : ℕ) (c : ℝ) :
    pole R p r (c • a) = c * pole R p r a := by
  by_cases hr : r < R.mult
  · have h := fits_lift R hp ha
    have ht : Fits R.mult (fun s => lift R p s (c • a))
        (fun j => c * coeff R.mult (fun s => lift R p s a) j) := by
      unfold Fits at *
      simpa only [lift_smul, mul_sub, Finset.mul_sum, mul_assoc, mul_zero] using h.const_mul c
    simp only [pole, ite_eq_left hr]
    exact ht.coeff_eq _ (by omega)
  simp [pole, hr]

theorem pole_add (hp : 0 ≤ p) (ha : Lip R M a) (hb : Lip R N b) (r : ℕ) :
    pole R p r (a+b) = pole R p r a + pole R p r b := by
  by_cases hr : r < R.mult
  · have h := fits_lift R hp ha
    have h' := fits_lift R hp hb
    have ht : Fits R.mult (fun s => lift R p s (a+b))
        (fun j => coeff R.mult (fun s => lift R p s a) j +
          coeff R.mult (fun s => lift R p s b) j) := by
      unfold Fits at *
      simpa only [lift_add R hp, add_mul, Finset.sum_add_distrib, add_sub_add_comm,
        add_zero] using h.add h'
    simp only [pole, ite_eq_left hr]
    exact ht.coeff_eq _ (by omega)
  simp [pole, hr]

/-- An algebraic extension suffices to evaluate the pole on powers
of a rotation. Continuity of this extension is not asserted. -/
theorem pole_linear (hp : 0 ≤ p) (r : ℕ) :
    ∃ L : R.ChartFunctions →ₗ[ℝ] ℝ, ∀ M a, Lip R M a → L a = pole R p r a := by
  let V : Submodule ℝ R.ChartFunctions :=
    { carrier := {a | ∃ M, Lip R M a}
      zero_mem' := ⟨0, Lip.zero R⟩
      add_mem' := by
        rintro _ _ ⟨M, hm⟩ ⟨N, hn⟩
        exact ⟨M+N, hm.add hn⟩
      smul_mem' := by
        rintro c _ ⟨M, hm⟩
        exact ⟨_, hm.smul c⟩ }
  let f : V →ₗ[ℝ] ℝ :=
    { toFun := fun a => pole R p r a
      map_add' := by
        rintro ⟨a, M, hm⟩ ⟨b, N, hn⟩
        exact pole_add R hp hm hn r
      map_smul' := by
        rintro c ⟨a, M, hm⟩
        exact pole_smul R hp hm r c }
  obtain ⟨L, hL⟩ := f.exists_extend
  exact ⟨L, fun M a h => LinearMap.congr_fun hL (⟨a, M, h⟩ : V)⟩

theorem pole_arc (hp : 0 ≤ p) (ha : Lip R M a) (hb : Lip R N b) (j r : ℕ) :
    AnalyticOnNhd ℝ (fun t => pole R p r ((Rotation.arc a b t)^j)) univ := by
  obtain ⟨L, hL⟩ := pole_linear R hp r
  have he (t : ℝ) : pole R p r ((Rotation.arc a b t)^j) =
      ∑ k ∈ Finset.range (j+1), cos t ^ k * (sin t ^ (j-k) *
        L (a^k * b^(j-k) * (↑(j.choose k)))) := by
    have hh := (ha.smul (cos t)).add (hb.smul (sin t))
    obtain ⟨D, _, hD⟩ := Lip.power R (|cos t| * M + |sin t| * N) j
    rw [Rotation.arc, ← hL D _ (hD _ hh), add_pow, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp_rw [he]
  intro t _
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (analyticAt_cos.pow k).mul ((analyticAt_sin.pow (j-k)).mul analyticAt_const)

end Radial

namespace Basin

open Radial

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X}
  {B : Basin q} {D : I → Basin q}

namespace Atlas

variable (A : B.Atlas) [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- Whole-chart Lipschitz bounds, uniformly over sample size. -/
theorem field_lip (hiid : IsIIDSample q Xs P) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      P.real {ω | ¬ Lip A.R.toResolutionAtlas M (A.field Xs (n, ω))} ≤ ε := by
  have hm (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  obtain ⟨P', hP', ⟨E⟩⟩ := A.L.exists_empiricalProcessLimit_chart hm hl hiid.indep
  obtain ⟨C, hp, hC⟩ := A.L.chartLipschitzTight hm hl hiid.indep E.Ψ_ae_eq _ (half_pos hε)
  have hu := A.chart_uniform hiid E
  obtain ⟨K, hk, hK⟩ := Uniform.bounded hu
  let D := (K+1)/(ε/2)
  have hd : 0 < D := by unfold D; positivity
  have hD (n : ℕ) : P.real {ω | D ≤ ‖E.Ψ n ω‖^2} ≤ ε/2 := by
    have hh := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => sq_nonneg ‖E.Ψ n ω‖) (Uniform.integrable hu n) D
    have hr := hK n
    simp only [abs_pow, abs_norm] at hr
    apply le_of_mul_le_mul_left _ hd
    rw [show D * (ε/2) = K+1 from div_mul_cancel₀ _ (half_pos hε).ne']
    exact hh.trans (hr.trans (le_add_of_nonneg_right zero_le_one))
  let M := max (√D) C
  have hM : 0 ≤ M := le_max_of_le_right hp.le
  refine ⟨M, hM, fun n => ?_⟩
  have h₂ := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hC n)
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hD n) h₂).trans_eq (add_halves ε)))
  filter_upwards [A.L.toResolvedLikelihood.ae_chartProcess_eq E n] with ω he hω
  refine or_iff_not_imp_left.mpr fun h₃ h₄ => hω ?_
  have hd' : ‖E.Ψ n ω‖ ≤ √D := (le_sqrt (norm_nonneg _) hd.le).mpr (le_of_not_ge h₃)
  refine ⟨hM, fun α => ?_, fun α u v => ?_⟩
  · rw [field, he, Pi.neg_apply, norm_neg]
    refine (ContinuousMap.norm_le _ hM).mpr fun u => ?_
    exact (ContinuousMap.norm_coe_le_norm (E.Ψ n ω) ⟨α, u⟩).trans
      (hd'.trans (le_max_left _ _))
  rw [field, he, Pi.neg_apply, ContinuousMap.neg_apply, ContinuousMap.neg_apply,
    neg_sub_neg, abs_sub_comm]
  exact (h₄ α u v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- Each empirical field, hence also a single observation, is
almost surely Lipschitz. No choice of a measurable seminorm is needed. -/
theorem field_regular (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∃ m : ℕ, Lip A.R.toResolutionAtlas m (A.field Xs (n, ω)) := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  refine ENNReal.le_of_forall_pos_le_add fun ε he _ => ?_
  obtain ⟨M, _, hM⟩ := A.field_lip hiid (show 0 < (ε:ℝ) from he)
  obtain ⟨m, hm⟩ := exists_nat_ge M
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans (hM n))
  exact fun ω hω h => hω ⟨m, h.mono hm⟩

theorem innovation_regular : ∀ᵐ x ∂q, ∃ m : ℕ, Lip A.R.toResolutionAtlas m (A.innovation x) := by
  have hiid := Stream.iid q
  have hv := hiid.measurePreserving 0
  have hm : MeasurableSet {x | ∃ m : ℕ, Lip A.R.toResolutionAtlas m (A.innovation x)} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun m =>
      (Lip.compact _ (m:ℝ)).measurableSet.preimage A.measurable_innovation
  suffices ∀ᵐ x ∂(Stream.law q).map (Stream.obs 0),
      ∃ m : ℕ, Lip A.R.toResolutionAtlas m (A.innovation x) by rwa [hv.map_eq] at this
  rw [ae_map_iff hv.measurable.aemeasurable hm]
  simpa only [field_eq, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
    sqrt_one, inv_one, one_smul] using A.field_regular hiid 1

end Atlas

namespace Atlas

variable (A : B.Atlas)

local notation "R" => A.R.toResolutionAtlas

/-- The coefficient on a power of the chart field. The factorial is
kept separate to make the zeroth column agree with the radial moments
after division by the amplitude. -/
def powerPole (j r : ℕ) (z : A.R.ChartFunctions) :=
  pole R (j/2) r (z^j)

theorem powerPole_eq {M : ℝ} {z : A.R.ChartFunctions} (hz : Lip R M z) (j : ℕ) :
    A.powerPole j 0 z = Gamma (A.R.rlct+j/2) * projection R (z^j) := by
  obtain ⟨_, _, h⟩ := Lip.power R M j
  exact primary R (by positivity) (h z hz)

theorem powerPole_zero {j : ℕ} (hj : 0 < j) (r : ℕ) : A.powerPole j r 0 = 0 := by
  obtain ⟨L, hL⟩ := pole_linear R (show 0 ≤ (j:ℝ)/2 by positivity) r
  rw [powerPole, zero_pow hj.ne', ← hL _ _ (Lip.zero R), map_zero]

theorem powerPole_smul {M : ℝ} {z : A.R.ChartFunctions} (hz : Lip R M z)
    (j r : ℕ) (s : ℝ) : A.powerPole j r (s • z) = s^j * A.powerPole j r z := by
  obtain ⟨_, _, h⟩ := Lip.power R M j
  rw [powerPole, smul_pow, pole_smul R (by positivity) (h z hz)]
  rfl

theorem powerPole_continuous (j r : ℕ) (M : ℝ) :
    ContinuousOn (A.powerPole j r) {z | Lip R M z} := by
  obtain ⟨N, _, h⟩ := Lip.power R M j
  exact (continuous_pole R (by positivity) N r).comp
    ((continuous_id.pow j).continuousOn) (fun _ hz => h _ hz)

end Atlas

variable [Fintype I] (A : ∀ i, (D i).Atlas)

/-- A common Lipschitz bound on all charts of all basins. -/
def chartCover : Rotation.Cover (ChartSpace A) where
  part n := {z | ∀ i, Lip (A i).R.toResolutionAtlas n (z i)}
  mono _ _ h _ hx i := (hx i).mono (Nat.cast_le.mpr h)
  zero n i := (Lip.zero _).mono (Nat.cast_nonneg n)
  compact n := by
    convert isCompact_univ_pi (fun i => Lip.compact (A i).R.toResolutionAtlas (n:ℝ)) using 1
    ext z
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  convex n _ hx _ hy _ _ ha hb he i := Lip.convex _ _ (hx i) (hy i) ha hb he
  scale n c := by
    obtain ⟨m, hm⟩ := exists_nat_ge (|c| * (n:ℝ))
    exact ⟨m, fun _ hx i => ((hx i).smul c).mono hm⟩

theorem regular_powerPole (i : I) (j r : ℕ) :
    (chartCover A).Regular (fun z => (A i).powerPole j r (z i)) :=
  fun n => ((A i).powerPole_continuous j r n).comp (continuous_apply i).continuousOn
    (fun _ hz => hz i)

theorem regular_fields_iff (z : ChartSpace A) : z ∈ (chartCover A).carrier ↔
    ∀ i, ∃ n : ℕ, Lip (A i).R.toResolutionAtlas n (z i) := by
  constructor
  · intro hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    exact fun i => ⟨m, hm i⟩
  intro h
  choose n hn using h
  exact mem_iUnion.mpr ⟨∑ i, n i, fun i => (hn i).mono (Nat.cast_le.mpr
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))⟩

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P]

theorem regular_innovations : ∀ᵐ x ∂q, innovations A x ∈ (chartCover A).carrier := by
  filter_upwards [ae_all_iff.mpr fun i => (A i).innovation_regular] with x hx
  exact (regular_fields_iff A _).mpr hx

theorem regular_fields (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, fields A Xs n ω ∈ (chartCover A).carrier := by
  filter_upwards [ae_all_iff.mpr fun i => (A i).field_regular hiid n] with ω hω
  exact (regular_fields_iff A _).mpr hω

theorem bounded_fields (hiid : IsIIDSample q Xs P) :
    (chartCover A).Bounded P (fields A Xs) := by
  intro ε hε
  let δ := ε / (Fintype.card I + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose M hm hM using fun i => (A i).field_lip hiid hd
  obtain ⟨m, h⟩ := exists_nat_ge (∑ i, M i)
  have hle (i : I) : M i ≤ m :=
    (Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)).trans h
  refine ⟨m, .of_forall fun n => ?_⟩
  let bad (i : I) := {ω | ¬ Lip (A i).R.toResolutionAtlas (M i) ((A i).field Xs (n, ω))}
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono (s₂ := ⋃ i, bad i) ?_).trans
    ((measureReal_iUnion_fintype_le bad).trans
      ((Finset.sum_le_sum (g := fun _ => δ) fun i _ => hM i n).trans ?_)))
  · intro ω hω
    by_contra h'
    exact hω (fun i => Lip.mono (not_not.mp (fun hi => h' (mem_iUnion.mpr ⟨i, hi⟩))) (hle i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : (Fintype.card I : ℝ)+1 ≠ 0))

namespace ChartLaw

variable {A} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)

include h hiid

theorem regular : (chartCover A).carrier ∈ ae μ :=
  (chartCover A).transfer h.limit (bounded_fields A hiid) (chartCover A).carrier_closed
    (regular_fields A hiid) (regular_fields A hiid)

theorem closed_regular_iff {S : Set (ChartSpace A)} (hs : (chartCover A).Closed S) :
    (∀ᵐ z ∂μ, z ∈ S) ↔ ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ j, x j ∈ V) →
      ∀ w : Fin n → ℝ, (∑ j, w j • innovations A (x j)) ∈ S :=
  (chartCover A).closed_iff h.matching hiid h.limit (fields_eq A Xs)
    (bounded_fields A hiid) (regular_fields A hiid) (regular_innovations A) hs

/-- The statistical identities are exact, with no asymptotic error. -/
theorem fields_mem {S : Set (ChartSpace A)} (hs : (chartCover A).Closed S)
    (he : ∀ᵐ z ∂μ, z ∈ S) (n : ℕ) : ∀ᵐ ω ∂P, fields A Xs n ω ∈ S := by
  obtain ⟨V, hv, hv'⟩ := (h.closed_regular_iff hiid hs).mp he
  have hi : ∀ᵐ ω ∂P, ∀ j, Xs j ω ∈ V :=
    ae_all_iff.mpr fun j => (hiid.measurePreserving j).quasiMeasurePreserving.ae hv
  filter_upwards [hi] with ω hω
  have ht := hv' n (fun j => Xs j ω) (fun j => hω j) (fun _ => (√n)⁻¹)
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun j => innovations A (Xs j ω))] at ht
  rwa [fields_eq]

/-- Portmanteau and its converse for probability-one constraints. -/
theorem exact_iff {S : Set (ChartSpace A)} (hs : (chartCover A).Closed S) :
    (∀ᵐ z ∂μ, z ∈ S) ↔ ∀ n, ∀ᵐ ω ∂P, fields A Xs n ω ∈ S :=
  ⟨h.fields_mem hiid hs, fun he => (chartCover A).transfer h.limit
    (bounded_fields A hiid) hs he (regular_fields A hiid)⟩

theorem map_regular {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {f : ChartSpace A → F} (hf : (chartCover A).Regular f) :
    TendstoInDistribution (fun n => f ∘ fields A Xs n) atTop f (fun _ => P) μ :=
  (chartCover A).map h.limit (bounded_fields A hiid) (regular_fields A hiid) hf

theorem density_regular_iff {f : ChartSpace A → ℝ} (hf : (chartCover A).Regular f)
    (ha : ∀ x ∈ (chartCover A).carrier, ∀ y ∈ (chartCover A).carrier,
      AnalyticOnNhd ℝ (fun t => f (Rotation.arc x y t)) univ) :
    μ.map f ≪ volume ↔ ¬ ∀ᵐ z ∂μ, f z = f 0 :=
  (chartCover A).density_iff (h.regular hiid) h.matching.invariant hf ha

/-- Strict inequalities have positive probability in the limit iff
they are possible at some finite sample size. -/
theorem open_regular_iff {F : Type*} [PseudoMetricSpace F] {f : ChartSpace A → F}
    (hf : (chartCover A).Regular f) {S : Set F} (hs : IsOpen S) :
    0 < μ (f ⁻¹' S) ↔ ∃ n, 0 < P ((f ∘ fields A Xs n) ⁻¹' S) := by
  have ht := h.exact_iff hiid ((chartCover A).closed_preimage hf hs.isClosed_compl)
  simpa only [ae_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_not, Set.preimage,
    comp_apply, not_forall, pos_iff_ne_zero] using not_congr ht

/-- Every power and every log coefficient jointly with the same
observation field. This includes nonessential charts. -/
theorem powerPole_joint (j r : ℕ) :
    TendstoInDistribution (fun n ω => (fields A Xs n ω,
      fun i => (A i).powerPole j r (fields A Xs n ω i))) atTop
      (fun z => (z, fun i => (A i).powerPole j r (z i))) (fun _ => P) μ :=
  h.map_regular hiid (f := fun z => (z, fun i => (A i).powerPole j r (z i))) fun n =>
    continuousOn_id.prodMk (continuousOn_pi.mpr fun i => regular_powerPole A i j r n)

end ChartLaw

end Basin

end Rati.SLT.Phase
