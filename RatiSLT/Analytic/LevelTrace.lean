/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PopulationScore
import RatiSLT.Tauberian

/-!
# Signed moments on hard sublevels of a singular loss

The marked radial Laplace calculation combined with the positive
Tauberian theorem gives a signed sublevel formula, with the exact
constant even when the entire leading contribution cancels. For
an insertion with resolved form K^p a, the leading coefficient is
T(a)/(λ+p). The proof first controls the absolute insertion, so it
never applies a positive-measure argument to signed weights.

In particular a rescaled mean of an observation's log density ratio
over K ≤ ε converges to the intrinsic WBIC influence. This gives a
geometric test of the Gaussian correction and its cancellation across
two competing basins, entirely in terms of the original sublevels.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Real Set SingularLearningTheory
open Radial

variable {X : Type*} [MeasurableSpace X] {q : Measure X}
  [IsProbabilityMeasure q] (B : Basin q)

local notation "K" => excessLoss q B.p B.w₀
local notation "μ" => priorMeasure B.φ B.W

/-- An unnormalized signed moment of the low-loss region. -/
def truncated (g : (Fin B.d → ℝ) → ℝ) (ε : ℝ) :=
  ∫ w in {w | K w ≤ ε}, g w ∂μ

/-- Average under the prior conditioned on the low-loss region. -/
def sublevelMean (g : (Fin B.d → ℝ) → ℝ) (ε : ℝ) :=
  B.truncated g ε / B.truncated 1 ε

namespace Atlas

variable {B} {A : B.Atlas} {p p' M M' D D' : ℝ} {g g' : (Fin B.d → ℝ) → ℝ}
  {a a' : A.R.ChartFunctions}

namespace Mark

omit [IsProbabilityMeasure q] in section
theorem absolute (h : A.Mark p M D g a) : A.Mark p M D |g| |a| where
  measurable := h.measurable.abs
  continuous := h.continuous.abs
  bounded := by simpa only [Pi.abs_apply, abs_abs] using h.bounded
  pullback α u := by
    simp only [Pi.abs_apply, ContinuousMap.abs_apply, h.pullback, abs_mul,
      abs_of_nonneg (rpow_nonneg
        (B.standing.rfv.excessLoss_nonneg _ (A.R.g_mapsTo α u.2)) p)]
  control := by
    refine ⟨h.control.nonneg, fun α => ?_, fun α u => ?_⟩
    · apply (ContinuousMap.norm_le _ h.control.nonneg).mpr
      intro u
      simpa only [Pi.abs_apply, ContinuousMap.abs_apply, norm_eq_abs, abs_abs] using
        (ContinuousMap.norm_le _ h.control.nonneg).mp (h.control.norm α) u
    simp only [Pi.abs_apply, ContinuousMap.abs_apply]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (h.control.variation α u)

theorem add (h : A.Mark p M D g a) (h' : A.Mark p M' D' g' a') :
    A.Mark p (M + M') (D + D') (g + g') (a + a') where
  measurable := h.measurable.add h'.measurable
  continuous := h.continuous.add h'.continuous
  bounded := by
    filter_upwards [h.bounded, h'.bounded] with w hw hv hi
    exact (abs_add_le _ _).trans (add_le_add (hw hi) (hv hi))
  pullback α u := by
    simp only [Pi.add_apply, ContinuousMap.add_apply, h.pullback, h'.pullback, mul_add]
  control := by
    refine ⟨add_nonneg h.control.nonneg h'.control.nonneg, fun α =>
      (norm_add_le _ _).trans (add_le_add (h.control.norm α) (h'.control.norm α)), fun α u => ?_⟩
    simp only [Pi.add_apply, ContinuousMap.add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.control.variation α u) (h'.control.variation α u))

/-- Products of signed observables can be treated on the same resolution,
with orders adding even on the zero faces. -/
theorem mul (h : A.Mark p M D g a) (h' : A.Mark p' M' D' g' a')
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hd : 0 ≤ D) :
    A.Mark (p+p') (2 * M * M') (D * D') (g * g') (a * a') where
  measurable := h.measurable.mul h'.measurable
  continuous := h.continuous.mul h'.continuous
  bounded := by
    filter_upwards [h.bounded, h'.bounded] with w hw hv hi
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hw hi) (hv hi) (abs_nonneg _) hd
  pullback α u := by
    have hk := B.standing.rfv.excessLoss_nonneg _ (A.R.g_mapsTo α u.2)
    simp only [Pi.mul_apply, ContinuousMap.mul_apply, h.pullback, h'.pullback,
      rpow_add_of_nonneg hk hp hp']
    ring
  control := by
    have hm := h.control.nonneg
    have hm' := h'.control.nonneg
    refine ⟨by positivity, fun α => ?_, fun α u => ?_⟩
    · apply (norm_mul_le _ _).trans
      exact mul_le_mul ((h.control.norm α).trans (by linarith)) (h'.control.norm α)
        (norm_nonneg _) (by positivity)
    let v := A.R.primaryZero α u
    have hx : |a α u| ≤ M := by
      simpa only [norm_eq_abs] using (ContinuousMap.norm_le _ hm).mp (h.control.norm α) u
    have hy : |a' α v| ≤ M' := by
      simpa only [norm_eq_abs] using (ContinuousMap.norm_le _ hm').mp (h'.control.norm α) v
    simp only [Pi.mul_apply, ContinuousMap.mul_apply]
    rw [show a α u * a' α u - a α v * a' α v =
        a α u * (a' α u - a' α v) + (a α u - a α v) * a' α v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul hx (h'.control.variation α u) (abs_nonneg _) hm)
      (mul_le_mul (h.control.variation α u) hy (abs_nonneg _)
        (mul_nonneg hm (Finset.sum_nonneg fun j _ => u.2.1 j)))).trans_eq (by ring)

end

local notation "T" => projection A.R.toResolutionAtlas

/-- The effective RLCT for this mark is λ+p. No positivity assumption on
the leading coefficient is used here. -/
theorem laplace_limit (h : A.Mark p M D g a) (hp : 0 ≤ p) (hd : 0 ≤ D) :
    Tendsto (fun t => (∫ w, g w * exp (-(t * K w)) ∂μ) /
      laplaceScale (B.lam+p) B.m t) atTop (𝓝 (T a * Gamma (B.lam+p))) := by
  obtain ⟨C, _, hC⟩ := A.moment_rate hp h.control.nonneg hd
  rw [mul_comm (T a)]
  have ht : Tendsto (fun t => B.moment p t g) atTop (𝓝 (Gamma (B.lam+p) * T a)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_log_atTop))
    filter_upwards [hC] with t h₁
    rw [norm_eq_abs]
    exact h₁ g a h
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  rw [moment, B.prior_integral, laplaceScale, laplaceScale,
    show -(B.lam+p) = -B.lam-p by ring, rpow_sub ht']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem positive_sublevel (h : A.Mark p M D g a) (hp : 0 ≤ p) (hd : 0 ≤ D)
    (hg : ∀ w, 0 ≤ g w) (ha : ∀ α u, 0 ≤ a α u) :
    Tendsto (fun ε => B.truncated g ε / llcScale (B.lam+p) B.m ε) (𝓝[>] 0)
      (𝓝 (T a / (B.lam+p))) :=
  Tauberian.sublevel_limit (add_pos_of_pos_of_nonneg B.positive_type.1 hp)
    (trace_nonneg A.R.toResolutionAtlas ha) (B.integrable_prior h.continuous)
    (.of_forall hg) B.excess_measurable.aemeasurable
    (B.prior_mem.mono fun w hw => B.standing.rfv.excessLoss_nonneg w hw)
    (h.laplace_limit hp hd)

/-- The signed sublevel asymptotic, also at a zero trace. Positivity is
only needed for the two auxiliary weights |g| and g + |g|. -/
theorem sublevel_limit (h : A.Mark p M D g a) (hp : 0 ≤ p) (hd : 0 ≤ D) :
    Tendsto (fun ε => B.truncated g ε / llcScale (B.lam+p) B.m ε) (𝓝[>] 0)
      (𝓝 (T a / (B.lam+p))) := by
  have hs := (h.add h.absolute).positive_sublevel hp (add_nonneg hd hd)
    (fun w => by change 0 ≤ g w + |g w|; linarith [neg_le_abs (g w)])
    (fun α u => by change 0 ≤ a α u + |a α u|; linarith [neg_le_abs (a α u)])
  have hu := h.absolute.positive_sublevel hp hd (fun w => abs_nonneg _) (fun α u => abs_nonneg _)
  have ht := hs.sub hu
  rw [map_add, add_div, add_sub_cancel_right] at ht
  refine ht.congr fun ε => ?_
  simp only [truncated, Pi.add_apply, integral_add
    (B.integrable_prior h.continuous).integrableOn
    (B.integrable_prior h.absolute.continuous).integrableOn, add_div, add_sub_cancel_right]

variable (A) in
theorem volume : Tendsto (fun ε => B.truncated 1 ε / llcScale B.lam B.m ε) (𝓝[>] 0)
    (𝓝 (T 1 / B.lam)) := by
  simpa only [add_zero] using A.unit.sublevel_limit le_rfl zero_le_one

/-- Conditional expectation on the sublevel, with the explicit radial
factor λ/(λ+p) and angular expectation T(a)/T(1). -/
theorem sublevel_mean (h : A.Mark p M D g a) (hp : 0 ≤ p) (hd : 0 ≤ D) :
    Tendsto (fun ε => B.sublevelMean g ε / ε ^ p) (𝓝[>] 0)
      (𝓝 (B.lam/(B.lam+p) * (T a / T 1))) := by
  have hv := div_pos A.mass_pos B.positive_type.1
  have ht := (h.sublevel_limit hp hd).div (volume A) hv.ne'
  rw [show T a / (B.lam+p) / (T 1 / B.lam) =
      B.lam/(B.lam+p) * (T a / T 1) by rw [div_div_eq_mul_div]; ring]
    at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε hε
  have he := (llcScale_pos (lam := B.lam) (theta := B.m) hε).ne'
  rw [Pi.div_apply]
  rw [show llcScale (B.lam+p) B.m ε = llcScale B.lam B.m ε * ε ^ p by
        rw [llcScale, llcScale, rpow_add hε.1]; ring, sublevelMean]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- Uncentered second moment, with its own radial law. -/
theorem square_mean (h : A.Mark p M D g a) (hp : 0 ≤ p) (hd : 0 ≤ D) :
    Tendsto (fun ε => B.sublevelMean (g ^ 2) ε / (ε ^ p)^2) (𝓝[>] 0)
      (𝓝 (B.lam/(B.lam+2*p) * (T (a ^ 2) / T 1))) := by
  have ht := (h.mul h hp hp hd).sublevel_mean (add_nonneg hp hp) (mul_nonneg hd hd)
  rw [two_mul, sq, sq]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [rpow_add (show 0 < ε from hε), sq]

/-- Signed cancellation may occur with nonzero fluctuations.
Cancellation of the absolute moment forces all the second moment to
disappear. This criterion uses only the original prior and loss. -/
theorem absolute_iff_square (h : A.Mark p M D g a) (hp : 0 ≤ p) (hd : 0 ≤ D) :
    Tendsto (fun ε => B.sublevelMean |g| ε / ε ^ p) (𝓝[>] 0) (𝓝 0) ↔
    Tendsto (fun ε => B.sublevelMean (g ^ 2) ε / (ε ^ p)^2) (𝓝[>] 0) (𝓝 0) := by
  have hl := B.positive_type.1
  have hm := A.mass_pos
  have hs : 0 ≤ T (a ^ 2) := trace_nonneg _ fun α u => by
    simp only [Pi.pow_apply, ContinuousMap.pow_apply]
    exact sq_nonneg _
  have le : T (a ^ 2) ≤ M * T |a| := by
    rw [← smul_eq_mul, ← map_smul]
    refine projection_mono _ fun α u => ?_
    simp only [Pi.pow_apply, ContinuousMap.pow_apply, Pi.smul_apply, ContinuousMap.smul_apply,
      Pi.abs_apply, ContinuousMap.abs_apply, smul_eq_mul]
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right
      (by
        simpa only [norm_eq_abs] using
          (ContinuousMap.norm_le _ h.control.nonneg).mp (h.control.norm α)
            (A.R.primaryZero α u)) (abs_nonneg _)
  have h₁ := h.absolute.sublevel_mean hp hd
  have h₂ := h.square_mean hp hd
  constructor
  · intro hu
    have he : T |a| = 0 := by
      have hv := tendsto_nhds_unique h₁ hu
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left
        (by positivity))).resolve_right hm.ne'
    rw [he, mul_zero] at le
    simpa only [le.antisymm hs, zero_div, mul_zero] using h₂
  intro hu
  have he : T (a ^ 2) = 0 := by
    have hv := tendsto_nhds_unique h₂ hu
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left
      (by positivity))).resolve_right hm.ne'
  have hsq := projection_sq _ hm |a|
  have ha : |a| ^ 2 = a ^ 2 := by
    ext α u
    simp only [Pi.pow_apply, ContinuousMap.pow_apply, Pi.abs_apply, ContinuousMap.abs_apply, sq_abs]
  rw [ha, he, mul_zero] at hsq
  have hz : T |a| = 0 := by nlinarith
  simpa only [hz, zero_div, mul_zero] using h₁

end Mark

theorem gain_succ {s : ℝ} (hs : 0 < s) :
    gain (s+1) * (s/(s+1/2)) = gain s := by
  rw [gain, gain, show s + 1 + 1/2 = s + 1/2 + 1 by ring,
    Gamma_add_one (by positivity), Gamma_add_one hs.ne']
  have := Gamma_pos_of_pos hs
  field_simp

end Atlas

/-- Score computed with a hard loss cutoff on the original space. -/
def levelScore (ε : ℝ) (x : X) :=
  Atlas.gain (B.lam + 1) * (B.sublevelMean (B.centeredLog x) ε / √ε)

namespace Atlas

variable {B} (A : B.Atlas)

/-- The radial law of the sublevel differs from that of the Gibbs
kernel, and precisely shifts the Gamma factor from gain λ to gain (λ+1). -/
theorem level_limit : ∀ᵐ x ∂q, Tendsto (fun ε => B.levelScore ε x)
    (𝓝[>] 0) (𝓝 (A.influence x)) := by
  filter_upwards [A.mark_ae] with x hx
  obtain ⟨M, D, hd, h⟩ := hx
  have ht := (h.sublevel_mean (by norm_num) hd).const_mul (gain (B.lam+1))
  rw [← mul_assoc, gain_succ B.positive_type.1] at ht
  rw [influence, correction_formula, div_mul_eq_mul_div, mul_div_assoc]
  simpa only [levelScore, sqrt_eq_rpow, mul_div_assoc] using ht

/-- The two hot WBIC corrections agree exactly when their hard cutoff
scores agree to leading order almost surely. The local exponents and
dimensions can differ. -/
theorem level_iff {C : Basin q} (F : C.Atlas) :
    (∀ᵐ x ∂q, Tendsto (fun ε => B.levelScore ε x - C.levelScore ε x)
      (𝓝[>] 0) (𝓝 0)) ↔ A.influence =ᵐ[q] F.influence := by
  constructor
  · intro h
    filter_upwards [A.level_limit, F.level_limit, h] with x ha hf hx
    exact sub_eq_zero.mp (tendsto_nhds_unique (ha.sub hf) hx)
  intro h
  filter_upwards [A.level_limit, F.level_limit, h] with x ha hf hx
  simpa only [hx, sub_self] using ha.sub hf

theorem level_cancellation_iff :
    (∀ᵐ x ∂q, Tendsto (fun ε => B.sublevelMean (B.centeredLog x) ε / √ε)
      (𝓝[>] 0) (𝓝 0)) ↔ A.influence =ᵐ[q] 0 := by
  have hp := gain_pos (add_pos B.positive_type.1 zero_lt_one)
  constructor
  · intro h
    filter_upwards [A.level_limit, h] with x ha hx
    exact tendsto_nhds_unique ha (by
      simpa only [mul_zero, levelScore, Pi.zero_apply] using hx.const_mul (gain (B.lam+1)))
  intro h
  filter_upwards [A.level_limit, h] with x ha hx
  change A.influence x = 0 at hx
  rw [hx] at ha
  simpa only [levelScore, mul_div_cancel_left₀ _ hp.ne', zero_div] using
    ha.div_const (gain (B.lam+1))

end Atlas
end Rati.SLT.Phase.Basin
