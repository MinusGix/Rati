/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MarkedAtlas

/-!
# Analytic tilts on a common resolution

Multiplication by a nonnegative analytic mark changes the orders
of the chart density by addition and the unit by multiplication.
We transport the identity of measures before reading off any
exponents. This gives a genuine Watanabe problem with unchanged
data law, likelihood and minimizer for each multi-index of powers.
There is no need to posit a second pair of volume exponents.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.MarkedAtlas

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ContDiff ENNReal

variable {d : ℕ} {K φ v : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
  {R : ResolutionAtlas K φ W}

/-- The analytic factor absorbs the new mark. Shrinking the
neighborhood permits hypotheses local to the parameter region. -/
theorem Admissible.prior (hv : Admissible K W v) (hφ : FundamentalConditionII φ W) :
    FundamentalConditionII (v * φ) W where
  semianalytic := hφ.semianalytic
  factor := by
    obtain ⟨U,ho,hw,A,D,hA,hAs,hD,hDa,h⟩ := hφ.factor
    let S := {x | AnalyticAt ℝ v x}
    refine ⟨U ∩ S,ho.inter (isOpen_analyticAt ℝ v),fun w h => ⟨hw h,hv.analytic w h⟩,A,v * D,
      fun w h => hA w h.1,hAs.mono inter_subset_left,
      fun w h => mul_nonneg (hv.nonneg w h) (hD w h),
      fun w h => (show AnalyticAt ℝ v w from h.2).mul (hDa w h.1),?_⟩
    intro w h'
    rw [Pi.mul_apply,Pi.mul_apply,h w h'.1,mul_left_comm]

/-- Smooth positive factors can be cancelled at the level of germs.
The remaining analytic product is in an integral domain. -/
theorem Admissible.germ_mul (hv : Admissible K W v) (hφ : FundamentalConditionII φ W)
    (hZ : ZeroSetConditions K φ W) {w} (hw : w ∈ W) (hK : K w = 0) :
    ¬ v * φ =ᶠ[𝓝 w] 0 := by
  obtain ⟨U,ho,hwU,A,D,hA,_,_,hDa,h⟩ := hφ.factor
  intro he
  have he' : (fun x => v x * D x) =ᶠ[𝓝 w] 0 := by
    filter_upwards [he,ho.mem_nhds (hwU hw)] with x hx hu
    rw [Pi.mul_apply,h x hu,mul_left_comm,Pi.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (hA x hu).ne'
  have hd := ((hv.analytic w hw).eventuallyEq_zero_or_of_mul (hDa w (hwU hw)) he').resolve_left
    (hv.germ w hw hK)
  apply hZ.prior_germ w hw hK
  filter_upwards [hd,ho.mem_nhds (hwU hw)] with x hx hu
  rw [h x hu,hx,Pi.zero_apply,mul_zero]

private theorem push {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {g : Y → Z}
    {u : Z → ℝ≥0∞} (hg : Measurable g) (hu : Measurable u) (μ : Measure Y) :
    (μ.map g).withDensity u = Measure.map g (μ.withDensity (u ∘ g)) := by
  ext1 s hs
  rw [withDensity_apply _ hs,setLIntegral_map hs hu hg,Measure.map_apply hg hs,
    withDensity_apply _ (hg hs)]
  rfl

namespace Factor

variable (F : Factor R v)

private theorem density_cont (a : R.ι) :
    ContinuousOn (fun x => (∏ j, x j ^ (R.h a j : ℝ)) * R.weight a x)
      (cube d (R.b a)) := by
  simp only [Real.rpow_natCast]
  exact (continuous_finsetProd _ (fun j _ => (continuous_apply j).pow _)).continuousOn.mul
    (R.weight_continuousOn a)

/-- Pull the mark through every pushforward. Only measurability on
the parameter region and on the closed cubes is needed. -/
theorem transport_of (hW : MeasurableSet W) (hφ : ContinuousOn φ W)
    (hv : ContinuousOn v W) (hp : ∀ w ∈ W, 0 ≤ v w) (ρ : R.ι → (Fin d → ℝ) → ℝ)
    (he : ∀ a, ∀ x ∈ cube d (R.b a),
      (∏ j, x j ^ (R.h a j : ℝ)) * R.weight a x * v (R.g a x) = ρ a x) :
    (volume.restrict W).withDensity (fun w => ENNReal.ofReal (R.χ w * (v * φ) w))
      = ∑ a, Measure.map (R.g a) ((volume.restrict (cube d (R.b a))).withDensity
        fun x => ENNReal.ofReal (ρ a x)) := by
  classical
  let u (w) := ENNReal.ofReal (W.piecewise v 0 w)
  have hu : Measurable u :=
    (hv.measurable_piecewise continuousOn_const hW).ennreal_ofReal
  have hpri : AEMeasurable (fun w => ENNReal.ofReal (R.χ w * φ w)) (volume.restrict W) :=
    (R.χ_measurable.aemeasurable.mul (hφ.aemeasurable hW)).ennreal_ofReal
  have ht : (volume.restrict W).withDensity (fun w => ENNReal.ofReal (R.χ w * (v * φ) w)) =
      ((volume.restrict W).withDensity (fun w => ENNReal.ofReal (R.χ w * φ w))).withDensity u := by
    rw [← withDensity_mul₀ hpri hu.aemeasurable]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hW] with w hw
    simp only [Pi.mul_apply,u,piecewise_eq_of_mem W v 0 hw]
    rw [← mul_assoc,mul_right_comm,ENNReal.ofReal_mul' (hp w hw)]
  rw [ht,R.transport,← Measure.sum_fintype,withDensity_sum,Measure.sum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : MeasurableSet (cube d (R.b a)) := by
    rw [cube_eq_pi]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [push (R.g_measurable a) hu,
    ← withDensity_mul₀ ((density_cont a).aemeasurable hc).ennreal_ofReal
      (hu.comp (R.g_measurable a)).aemeasurable]
  apply congrArg (Measure.map (R.g a))
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hc] with x hx
  have hw := R.g_mapsTo a hx
  simp only [Pi.mul_apply,comp_apply,u,piecewise_eq_of_mem W v 0 hw]
  rw [← ENNReal.ofReal_mul' (hp _ hw),he a x hx]

/-- Change of density by a principalized analytic mark. -/
theorem transport (hW : MeasurableSet W) (hφ : ContinuousOn φ W) (hv : Admissible K W v) :
    (volume.restrict W).withDensity (fun w => ENNReal.ofReal (R.χ w * (v * φ) w))
      = ∑ a, Measure.map (R.g a) ((volume.restrict (cube d (R.b a))).withDensity
        fun x => ENNReal.ofReal ((∏ j, x j ^ ((R.h a j + F.order a j : ℕ) : ℝ)) *
          (F.unit a x * R.weight a x))) := by
  refine transport_of hW hφ hv.analytic.continuousOn hv.nonneg _ ?_
  intro a x hx
  rw [F.eq a x hx]
  simp only [Real.rpow_natCast,pow_add,Finset.prod_mul_distrib]
  ac_rfl

/-- The chart maps, loss orders and localization do not change.
The prior orders and units change componentwise. -/
def atlas (hW : MeasurableSet W) (hφ : ContinuousOn φ W) (hv : Admissible K W v) :
    ResolutionAtlas K (v * φ) W where
  ι := R.ι
  b := R.b
  b_pos := R.b_pos
  k := R.k
  h a j := R.h a j + F.order a j
  active := R.active
  g := R.g
  g_analytic := R.g_analytic
  g_measurable := R.g_measurable
  g_mapsTo := R.g_mapsTo
  monomial := R.monomial
  weight a x := F.unit a x * R.weight a x
  weight_nonneg a x hx := mul_nonneg (F.pos a x hx).le (R.weight_nonneg a x hx)
  weight_contDiffOn a := (F.smooth a).mul (R.weight_contDiffOn a)
  χ := R.χ
  χ_measurable := R.χ_measurable
  χ_nonneg := R.χ_nonneg
  χ_le_one := R.χ_le_one
  δ := R.δ
  δ_pos := R.δ_pos
  χ_eq_one := R.χ_eq_one
  transport := F.transport hW hφ hv

theorem weight_pos (hW : MeasurableSet W) (hφ : ContinuousOn φ W)
    (hv : Admissible K W v) (hR : ∀ a, 0 < R.weight a 0) :
    ∀ a, 0 < (F.atlas hW hφ hv).weight a 0 :=
  fun a => mul_pos (F.pos a _ (mem_cube.mpr fun _ => ⟨le_rfl,(R.b_pos a).le⟩)) (hR a)

end Factor

/-- Read off the true volume exponents. No measurability of the
loss outside the region is assumed. -/
theorem exponents (R : ResolutionAtlas K φ W) (hR : ∀ a, 0 < R.weight a 0)
    (hW : MeasurableSet W) (hK : ContinuousOn K W) (hφ : FundamentalConditionII φ W) :
    HasLLCExponentsOn (priorMeasure φ univ) W K R.rlct R.mult := by
  classical
  have hf := hφ.continuousOn.aemeasurable hW (μ := volume)
  have hp : ∀ w ∈ W, 0 ≤ φ w := fun _ hw => hφ.nonneg hw
  let A := NondegenerateResolutionAtlas.ofWeightPos R hR
  have he : ∀ w ∈ W, K w = W.piecewise K 0 w :=
    fun w hw => (piecewise_eq_of_mem W _ _ hw).symm
  exact (isSingularityType_iff hW hp hf).mp
    (((A.congr he).isSingularityType hW
      (hK.measurable_piecewise continuousOn_const hW) hp hf).congr (fun w hw => (he w hw).symm))

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Basin q} {J : Type*} {u : J → (Fin B.d → ℝ) → ℝ}

/-- One resolution with named orders for a family of analytic
costs. Construction uses the original standing assumptions. -/
structure Family (B : Basin q) (u : J → (Fin B.d → ℝ) → ℝ) where
  mark : ∀ i, Admissible (excessLoss q B.p B.w₀) B.W (u i)
  base : ResolutionAtlas (excessLoss q B.p B.w₀) B.φ B.W
  pos : ∀ a, 0 < base.weight a 0
  factors : ∀ i, Factor base (u i)

namespace Family

theorem exists_of_admissible [Finite J]
    (hu : ∀ i, Admissible (excessLoss q B.p B.w₀) B.W (u i)) :
    Nonempty (Family B u) := by
  obtain ⟨R,hR,⟨F⟩⟩ := simultaneous B hu
  exact ⟨⟨hu,R,hR,F⟩⟩

variable [Fintype J] (A : Family B u) (n : J → ℕ)

/-- Prior density is multiplied by the prescribed powers of all marks. -/
def changed : ResolutionAtlas (excessLoss q B.p B.w₀) (product u n * B.φ) B.W :=
  (Factor.product A.factors n).atlas B.standing.compact.measurableSet B.prior.continuousOn
    (Admissible.product A.mark n)

omit [IsProbabilityMeasure q] in
theorem changed_order (a : A.base.ι) (j : Fin B.d) :
    (A.changed n).h a j = A.base.h a j + ∑ i, n i * (A.factors i).order a j := rfl

omit [IsProbabilityMeasure q] in
theorem changed_pos : ∀ a, 0 < (A.changed n).weight a 0 :=
  (Factor.product A.factors n).weight_pos _ _ _ A.pos

private theorem continuous (B : Basin q) : ContinuousOn (excessLoss q B.p B.w₀) B.W := by
  obtain ⟨_,_,h,h'⟩ := B.standing.analyticOnNhd_excessLoss
  exact h'.continuousOn.mono h

theorem changed_exponents :
    HasLLCExponentsOn (priorMeasure (product u n * B.φ) univ) B.W (excessLoss q B.p B.w₀)
      (A.changed n).rlct (A.changed n).mult :=
  exponents (A.changed n) (A.changed_pos n) B.standing.compact.measurableSet (continuous B)
    ((Admissible.product A.mark n).prior B.prior)

include A in
theorem changed_zeroSet :
    ZeroSetConditions (excessLoss q B.p B.w₀) (product u n * B.φ) B.W where
  loss_germ := B.zeroSet.loss_germ
  prior_germ _ := (Admissible.product A.mark n).germ_mul B.prior B.zeroSet
  sublevel_mass _ h := Signal.sublevel_mass_of_exponents (A.changed_exponents n) h

/-- A certified change of prior for the whole empirical theory. -/
def tilt : B.Tilt where
  cost := product u n
  nonneg := (Admissible.product A.mark n).nonneg
  lam := (A.changed n).rlct
  m := (A.changed n).mult
  prior := (Admissible.product A.mark n).prior B.prior
  zeroSet := A.changed_zeroSet n
  exponents := A.changed_exponents n

/-- Every fixed multi-index has a two-sided empirical posterior rate,
with the multiplicity correction taken from the same resolved charts. -/
theorem moment_rate {Xs : ℕ → Ω → X} {β : ℝ} (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    HasRateInProbability P (temperedCost B.p B.W B.φ (product u n) β Xs)
      (fun t => (t : ℝ) ^ (B.lam - (A.changed n).rlct) *
        log t ^ (((A.changed n).mult : ℝ) - B.m)) :=
  temperedCost_rate B.standing B.prior (A.tilt n).prior B.zeroSet (A.tilt n).zeroSet
    B.exponents (A.tilt n).exponents hβ hiid

omit [Fintype J] in
/-- Calibration on the original prior. -/
theorem original :
    A.base.rlct = B.lam ∧ A.base.mult = B.m := by
  have he := (exponents A.base A.pos B.standing.compact.measurableSet
    (continuous B) B.prior).unique B.exponents
  exact ⟨he.1,Nat.cast_injective (R := ℝ) he.2⟩

theorem at_zero :
    (A.changed 0).rlct = B.lam ∧ (A.changed 0).mult = B.m := by
  have h : product u 0 * B.φ = B.φ := by
    funext w
    simp [product]
  have hm := A.changed_exponents 0
  rw [congrArg (fun f => priorMeasure f univ) h] at hm
  have he := hm.unique B.exponents
  exact ⟨he.1,Nat.cast_injective (R := ℝ) he.2⟩

end Family

/-- No separate germ check is required for the square of a globally
analytic function which is nonzero somewhere. -/
theorem Admissible.square (ha : AnalyticOnNhd ℝ v univ) (h : ∃ w, v w ≠ 0) :
    Admissible K W (fun x => v x ^ 2) where
  analytic w _ := (ha w (mem_univ _)).pow _
  nonneg _ _ := sq_nonneg _
  germ w _ _ he := by
    have he' : v =ᶠ[𝓝 w] 0 := by
      filter_upwards [he] with x hx
      exact sq_eq_zero_iff.mp hx
    obtain ⟨x,hx⟩ := h
    exact hx (congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he') x)

/-- Direct entry point for a single prior modification, including a
square that vanishes on the whole set of optimal parameters. -/
theorem Admissible.exists_tilt {f : (Fin B.d → ℝ) → ℝ}
    (hf : Admissible (excessLoss q B.p B.w₀) B.W f) :
    ∃ T : B.Tilt, T.cost = f := by
  obtain ⟨A⟩ := Family.exists_of_admissible (B := B) (u := fun _ : Unit => f) fun _ => hf
  refine ⟨A.tilt 1,?_⟩
  change MarkedAtlas.product (fun _ : Unit => f) 1 = f
  funext w
  simp [MarkedAtlas.product]

/-- Analyticity and nonvanishing of the germ suffice for a specified
two-exponent posterior law. The coefficients are independent of the
sample space and of the fixed inverse temperature. -/
theorem Admissible.empirical {f : (Fin B.d → ℝ) → ℝ}
    (hf : Admissible (excessLoss q B.p B.w₀) B.W f) :
    ∃ T : B.Tilt, T.cost = f ∧ ∀ {Xs : ℕ → Ω → X} {β : ℝ},
      0 < β → IsIIDSample q Xs P →
        HasRateInProbability P (temperedCost B.p B.W B.φ f β Xs)
          (fun t => (t : ℝ) ^ (B.lam - T.lam) * log t ^ ((T.m : ℝ) - B.m)) := by
  obtain ⟨T,rfl⟩ := hf.exists_tilt
  exact ⟨T,rfl,fun {_ _} hβ hiid => temperedCost_rate B.standing B.prior T.prior
    B.zeroSet T.zeroSet B.exponents T.exponents hβ hiid⟩

end Rati.SLT.Phase.Basin.MarkedAtlas
