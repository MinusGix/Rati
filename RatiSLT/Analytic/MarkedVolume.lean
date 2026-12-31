/-
Copyright (c) 2026 Rati Contributors, Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors, Rohan Hitchcock
-/
import RatiSLT.Analytic.JumpingLocus
import RatiSLT.Analytic.RealCube
import RatiSLT.Phase.Observable

/-!
# Volume exponents for all real powers of finitely many analytic marks

Nonintegral powers can give priors outside the analytic hypothesis.
The original atlas still transports their measures. On each chart
the real orders add and the remaining weight is continuous and
positive at the origin. This proves the full two-exponent law on
every stratum of the lower envelope, including its walls. The same
calculation decides the sublevel filtration for each such tilt.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.MarkedAtlas.Family

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal
open Asymptotics

variable {X : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} {J : Type*} [Fintype J] {u : J → (Fin B.d → ℝ) → ℝ}
  (A : Family B u) (r : J → ℝ)

/-- The charge at a real vector of powers. A zero power contributes
one, including on the zero set of the corresponding mark. -/
def charge {Y : Type*} (u : J → Y → ℝ) (r : J → ℝ) (x : Y) : ℝ :=
  ∏ i, u i x ^ r i

theorem charge_nat (n : J → ℕ) : charge u (fun i => n i) = product u n := by
  ext x
  simp [charge,product]

include A in
theorem charge_continuous (hr : 0 ≤ r) : ContinuousOn (charge u r) B.W :=
  continuousOn_finsetProd _ fun i _ =>
    ((A.mark i).analytic.continuousOn).rpow_const fun _ _ => .inr (hr i)

include A in
theorem charge_nonneg {x} (hx : x ∈ B.W) : 0 ≤ charge u r x :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg ((A.mark i).nonneg x hx) _

/-- Residual density after extracting the real orders. -/
def residual (a : A.base.ι) (x : Fin B.d → ℝ) : ℝ :=
  (∏ i, (A.factors i).unit a x ^ r i) * A.base.weight a x

def density (a : A.base.ι) (x : Fin B.d → ℝ) : ℝ :=
  (∏ j, x j ^ A.order r a j) * A.residual r a x

def measure (a : A.base.ι) : Measure (Fin B.d → ℝ) :=
  volume.withDensity fun x => ENNReal.ofReal (A.density r a x)

def mass (a : A.base.ι) : ℝ → ℝ :=
  sublevelVol (A.measure r a) (cube B.d (A.base.b a)) (A.base.cubeMonomial a)

theorem residual_pos (a : A.base.ι) : 0 < A.residual r a 0 := by
  have hz : (0 : Fin B.d → ℝ) ∈ cube B.d (A.base.b a) :=
    mem_cube.mpr fun _ => ⟨le_rfl,(A.base.b_pos a).le⟩
  exact mul_pos (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos ((A.factors i).pos a _ hz) _) (A.pos a)

theorem residual_continuous (a : A.base.ι) :
    ContinuousOn (A.residual r a) (cube B.d (A.base.b a)) :=
  (continuousOn_finsetProd _ fun i _ =>
    ((A.factors i).smooth a).continuousOn.rpow_const
      fun x hx => .inl ((A.factors i).pos a x hx).ne').mul (A.base.weight_continuousOn a)

theorem finite (hr : 0 ≤ r) (a : A.base.ι) :
    A.measure r a (cube B.d (A.base.b a)) ≠ ∞ :=
  RealCube.finite ((RealCube.continuous_density _ (A.order_nonneg r hr a)).continuousOn.mul
    (A.residual_continuous r a))

theorem chart_law (hr : 0 ≤ r) (a : A.base.ι) :
    A.mass r a =Θ[𝓝[>] 0] llcScale (A.chart r a) (A.depth r a) := by
  have he : A.face r (A.chart r a) a =
      Finset.univ.filter fun j => 0 < A.base.k a j ∧ A.row r a j = A.chart r a := by
    ext j
    simp only [A.mem_face,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [depth,he]
  exact RealCube.weighted (A.base.k a) (A.order r a) (A.order_nonneg r hr a)
    (fun _ hj => A.chart_le r hj) (A.chart_witness r a) (A.base.b_pos a)
    (A.residual_continuous r a) (A.residual_pos r a)

theorem density_eq (hr : 0 ≤ r) (a : A.base.ι) {x} (hx : x ∈ cube B.d (A.base.b a)) :
    (∏ j, x j ^ (A.base.h a j : ℝ)) * A.base.weight a x *
      charge u r (A.base.g a x) = A.density r a x := by
  have hx' (j) : 0 ≤ x j := (mem_cube.mp hx j).1
  have he (i : J) : u i (A.base.g a x) ^ r i =
      (∏ j, (x j ^ (A.factors i).order a j) ^ r i) * (A.factors i).unit a x ^ r i := by
    rw [(A.factors i).eq a x hx,
      Real.mul_rpow (Finset.prod_nonneg fun j _ => pow_nonneg (hx' j) _)
        ((A.factors i).pos a _ hx).le,
      Real.finsetProd_rpow _ _ (fun j _ => pow_nonneg (hx' j) _)]
  have hj (j : Fin B.d) : x j ^ A.order r a j =
      x j ^ (A.base.h a j : ℝ) * ∏ i, (x j ^ (A.factors i).order a j) ^ r i := by
    have h (i : J) : 0 ≤ r i * (A.factors i).order a j :=
      mul_nonneg (hr i) (Nat.cast_nonneg _)
    rw [order,Real.rpow_add_of_nonneg (hx' j) (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i _ => h i),
      Real.rpow_sum_of_nonneg (hx' j) (fun i _ => h i)]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      rw [mul_comm (r i),Real.rpow_natCast_mul (hx' j)]
  simp only [charge,he,density,hj,residual,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset (Fin B.d)))]
  ac_rfl

theorem transport (hr : 0 ≤ r) :
    (volume.restrict B.W).withDensity
      (fun w => ENNReal.ofReal (A.base.χ w * (charge u r * B.φ) w))
      = ∑ a, Measure.map (A.base.g a)
        ((volume.restrict (cube B.d (A.base.b a))).withDensity
          fun x => ENNReal.ofReal (A.density r a x)) :=
  Factor.transport_of B.standing.compact.measurableSet B.prior.continuousOn
    (A.charge_continuous r hr) (fun _ hw => A.charge_nonneg r hw)
    (A.density r) (fun a _ hx => A.density_eq r hr a hx)

variable [IsProbabilityMeasure q]

/-- Chart contribution from a measurable restriction. -/
def portion (E : Set (Fin B.d → ℝ)) (a : A.base.ι) : ℝ → ℝ :=
  sublevelVol (A.measure r a) (cube B.d (A.base.b a) ∩ A.base.g a ⁻¹' E)
    (A.base.cubeMonomial a)

/-- Below the common localization threshold the decomposition is
exact for every measurable restriction. Adapted from Rohan Hitchcock's
`ResolutionAtlas.priorMeasure_inter_sublevel_eq_sum` (Apache 2.0)
with the real densities above. -/
theorem decompose_on (hr : 0 ≤ r) {E : Set (Fin B.d → ℝ)} (hE : MeasurableSet E)
    {ε : ℝ} (hε : ε < A.base.δ) :
    sublevelVol (priorMeasure (charge u r * B.φ) univ) (B.W ∩ E) B.excess ε =
      ∑ a, A.portion r E a ε := by
  have hW := B.standing.compact.measurableSet
  let S := E ∩ {w | B.excess w ≤ ε}
  have hs : MeasurableSet S :=
    hE.inter (measurableSet_le B.excess_measurable measurable_const)
  have he : priorMeasure (charge u r * B.φ) univ (B.W ∩ E ∩ {w | B.excess w ≤ ε}) =
      ((volume.restrict B.W).withDensity
        fun w => ENNReal.ofReal (A.base.χ w * (charge u r * B.φ) w)) S := by
    rw [priorMeasure,Measure.restrict_univ,withDensity_apply _ hs,Measure.restrict_restrict hs,
      inter_assoc,inter_comm B.W,withDensity_apply _ (hs.inter hW)]
    refine setLIntegral_congr_fun (hs.inter hW) fun w hw => ?_
    rw [A.base.χ_eq_one w hw.2 (lt_of_le_of_lt hw.1.2 hε),one_mul]
  have hm : priorMeasure (charge u r * B.φ) univ (B.W ∩ E ∩ {w | B.excess w ≤ ε}) =
      ∑ a, A.measure r a (cube B.d (A.base.b a) ∩ A.base.g a ⁻¹' E ∩
        {x | A.base.cubeMonomial a x ≤ ε}) := by
    rw [he,A.transport r hr,sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp : A.base.g a ⁻¹' S ∩ cube B.d (A.base.b a)
        = cube B.d (A.base.b a) ∩ A.base.g a ⁻¹' E ∩ {x | A.base.cubeMonomial a x ≤ ε} := by
      ext x
      constructor
      · rintro ⟨⟨hw,h⟩,hx⟩
        exact ⟨⟨hx,hw⟩,(A.base.monomial a x hx).symm.trans_le h⟩
      · rintro ⟨⟨hx,hw⟩,h⟩
        exact ⟨⟨hw,(A.base.monomial a x hx).trans_le h⟩,hx⟩
    rw [Measure.map_apply (A.base.g_measurable a) hs,
      withDensity_apply _ ((A.base.g_measurable a) hs),
      Measure.restrict_restrict ((A.base.g_measurable a) hs),hp,measure,
      withDensity_apply _ (((A.base.measurableSet_cube a).inter
        ((A.base.g_measurable a) hE)).inter
        (measurableSet_le (A.base.measurable_cubeMonomial a) measurable_const))]
  rw [sublevelVol,hm,ENNReal.toReal_sum fun a _ =>
    ne_top_of_le_ne_top (A.finite r hr a)
      (measure_mono (inter_subset_left.trans inter_subset_left))]
  rfl

theorem decompose (hr : 0 ≤ r) {ε : ℝ} (hε : ε < A.base.δ) :
    sublevelVol (priorMeasure (charge u r * B.φ) univ) B.W B.excess ε =
      ∑ a, A.mass r a ε := by
  simpa only [portion,mass,preimage_univ,inter_univ] using
    A.decompose_on r hr MeasurableSet.univ hε

/-- Global learning coefficient and multiplicity for *all* real,
nonnegative powers. No analytic extension of those powers is used. -/
theorem volume_law (hr : 0 ≤ r) :
    HasLLCExponentsOn (priorMeasure (charge u r * B.φ) univ) B.W B.excess
      (A.lam r) (A.mult r) := by
  have h : sublevelVol (priorMeasure (charge u r * B.φ) univ) B.W B.excess
      =ᶠ[𝓝[>] 0] fun ε => ∑ a, A.mass r a ε := by
    filter_upwards [Ioo_mem_nhdsGT A.base.δ_pos] with ε hε using A.decompose r hr hε.2
  obtain ⟨a,hc,hd⟩ := A.essential r
  refine (h.trans_isTheta ?_)
  refine isTheta_sum_of_isBigO (F := A.mass r) a (fun b => ?_) ?_
    (fun _ => Eventually.of_forall fun _ => sublevelVol_nonneg _ _ _ _)
  · refine (A.chart_law r hr b).1.trans (isBigO_llcScale_of_lex ?_)
    rcases (A.lam_le_chart r b).lt_or_eq with hl|hl
    · exact .inl hl
    exact .inr ⟨hl,Nat.cast_le.mpr (A.depth_le r hl.symm)⟩
  · rw [← hc,← hd]
    exact (A.chart_law r hr a).2

include A in
omit [IsProbabilityMeasure q] in
/-- The measure used in the sublevel and market APIs agrees on
the region. No measurability is imposed outside it. -/
theorem weighted_restrict (hr : 0 ≤ r) :
    (weightedPrior B.base (charge u r)).restrict B.W =
      (priorMeasure (charge u r * B.φ) univ).restrict B.W := by
  have hw := B.standing.compact.measurableSet
  rw [weightedPrior,Basin.base,priorMeasure,priorMeasure,Measure.restrict_univ,
    restrict_withDensity hw,restrict_withDensity hw,restrict_withDensity hw,
    ← withDensity_mul₀ (B.prior.continuousOn.aemeasurable hw).ennreal_ofReal
      ((A.charge_continuous r hr).aemeasurable hw).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hw] with w hw
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (A.charge_nonneg r hw),mul_comm]

theorem weighted_law (hr : 0 ≤ r) :
    HasLLCExponentsOn (weightedPrior B.base (charge u r)) B.W B.excess (A.lam r) (A.mult r) := by
  have he : sublevelVol (weightedPrior B.base (charge u r)) B.W B.excess =
      sublevelVol (priorMeasure (charge u r * B.φ) univ) B.W B.excess := by
    funext ε
    have hw := B.standing.compact.measurableSet
    rw [sublevelVol,sublevelVol,inter_comm,← Measure.restrict_apply' hw,
      A.weighted_restrict r hr,Measure.restrict_apply' hw,inter_comm]
  rw [HasLLCExponentsOn,he]
  exact A.volume_law r hr

theorem bounded_iff (hr : 0 ≤ r) {s t : ℝ} :
    Sublevel.Bounded (weightedPrior B.base (charge u r)) B.W B.excess s t ↔ A.Passes r s t :=
  (Sublevel.threshold (A.weighted_law r hr)).trans (A.passes_iff r).symm

section Ideals

variable {f : J → C(Fin B.d → ℝ, ℝ)}
  (D : Family B (fun i => Sublevel.Region.square (f i)))

omit [IsProbabilityMeasure q] in
theorem square_product (n : J → ℕ) :
    Sublevel.Region.square (∏ i, f i ^ n i) =
      charge (fun i => Sublevel.Region.square (f i)) (fun i => (n i : ℝ)) := by
  funext x
  simp only [charge,Sublevel.Region.square,ContinuousMap.prod_apply,ContinuousMap.pow_apply,
    Real.rpow_natCast,← Finset.prod_pow,← pow_mul]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm (n i)]

/-- Simultaneous jumping loci of products of analytic observables in
the sublevel filtration. The logarithmic test counts only equalities
in one chart and applies also at intersections of walls. -/
theorem ideal_iff (n : J → ℕ) (s t : ℝ) :
    (∏ i, f i ^ n i) ∈ B.sublevelRegion.ideal s t ↔ D.Passes (fun i => n i) s t := by
  rw [B.sublevelRegion.mem_iff,square_product]
  exact D.bounded_iff _ (fun _ => Nat.cast_nonneg _)

/-- With t = 0 these are exactly strict rational linear inequalities. -/
theorem strict_iff (n : J → ℕ) (s : ℝ) :
    (∏ i, f i ^ n i) ∈ B.sublevelRegion.ideal s 0 ↔
      ∀ a j, 0 < D.base.k a j →
        (2 * D.base.k a j : ℝ) * s <
          D.base.h a j + (∑ i, (n i : ℝ) * (D.factors i).order a j) + 1 := by
  rw [D.ideal_iff,D.passes_zero]
  refine forall_congr' fun a => forall_congr' fun j => forall_congr' fun hk => ?_
  rw [row,order,lt_div_iff₀ (by positivity),mul_comm s]

/-- The same strict halfspaces characterize the actual inverse-loss
moment with the convention at exact zeros made explicit. -/
theorem integrable_iff (n : J → ℕ) {s : ℝ} (hs : 0 < s) :
    ((∀ᵐ w ∂B.base.restrict B.W, (∏ i, f i ^ n i) w ≠ 0 → 0 < B.excess w) ∧
      IntegrableOn (fun w => B.excess w ^ (-s) * ((∏ i, f i ^ n i) w) ^ 2) B.W B.base) ↔
      s < D.lam (fun i => n i) := by
  rw [← B.sublevelRegion.mem_iff_moment _ hs,D.ideal_iff,D.passes_zero,D.lt_lam_iff]

/-- No local type inputs for the modified priors are required. -/
theorem analytic_ideals (ha : ∀ i, AnalyticOnNhd ℝ (f i) univ) (hn : ∀ i, ∃ w, f i w ≠ 0) :
    ∃ D : Family B (fun i => Sublevel.Region.square (f i)), ∀ (n : J → ℕ) s t,
      (∏ i, f i ^ n i) ∈ B.sublevelRegion.ideal s t ↔ D.Passes (fun i => n i) s t := by
  obtain ⟨D⟩ := exists_of_admissible (B := B) (u := fun i => Sublevel.Region.square (f i))
    fun i => Admissible.square (ha i) (hn i)
  exact ⟨D,D.ideal_iff⟩

end Ideals

end Rati.SLT.Phase.Basin.MarkedAtlas.Family
