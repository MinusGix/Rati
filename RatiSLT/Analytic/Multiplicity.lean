/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Radial

/-!
# One fewer primary coordinate

The leading radial estimate is uniform over primary-Lipschitz marks.
For the next term we need continuous marks on a cube where the
density exponent on one primary coordinate has been raised by one.
This drops the pole order by one, or increases the RLCT if the
coordinate was the only primary one. After multiplying by log t
there is a finite limit in both cases.
-/

noncomputable section
namespace Rati.SLT.Phase.Radial

open Filter Topology MeasureTheory Set Real SingularLearningTheory

variable {d : ℕ} {K φ : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
  (R : ResolutionAtlas K φ W) {p M t ε : ℝ}

theorem tendsto_marked (hp : 0 ≤ p) {a : R.ChartFunctions} (ha : Bound R M a) :
    Tendsto (fun t => sum R 1 p t 0 (R.chartWeightCM * a)) atTop
      (𝓝 (Gamma (R.rlct+p) * projection R a)) := by
  obtain ⟨C, _, hc⟩ := marked_rate R one_pos hp (le_refl 0) ha.nonneg
  rw [← gamma_limit R hp]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hc, (tendsto_const_nhds.div_atTop
    (a := C) tendsto_log_atTop).eventually_lt_const hε] with t ht he
  rw [Real.dist_eq]
  exact (ht 0 a (Bound.zero R le_rfl) ha).trans_lt he

private theorem approximate (a : R.ChartFunctions) (hε : 0 < ε) :
    ∃ b M, Bound R M b ∧ (∀ α, ‖b α - a α‖ ≤ ε) ∧ projection R b = projection R a := by
  choose b L h₁ h₂ h₃ using fun α => R.exists_chart_amplitude_approx α (a α) hε
  obtain ⟨N, hN⟩ := Finite.bddAbove_range L
  refine ⟨b, max N ‖b‖, ⟨(norm_nonneg _).trans (le_max_right _ _), fun α =>
    (norm_le_pi_norm b α).trans (le_max_right _ _), fun α u =>
      (h₃ α u).trans (mul_le_mul_of_nonneg_right
        ((hN (mem_range_self α)).trans (le_max_left _ _))
        (Finset.sum_nonneg fun j _ => u.2.1 j))⟩, h₁, ?_⟩
  have eq (α : R.ι) (v : Fin d → ℝ) : b α (R.primaryZero α v) = a α (R.primaryZero α v) := by
    let u := R.primaryZero α v
    have hu : R.primaryZero α u = u := by
      ext i
      have hi := mem_cube.mp u.2 i
      simp only [ResolutionAtlas.primaryZero, min_eq_right hi.2, max_eq_right hi.1]
      split <;> simp_all [u, ResolutionAtlas.primaryZero]
    simpa only [hu] using h₂ α u
  exact le_antisymm (projection_mono R fun α v => (eq α v).le)
    (projection_mono R fun α v => (eq α v).ge)

private theorem difference_bound (hp : 0 ≤ p) (ht : 1 < t)
    {a b : R.ChartFunctions} (he : ∀ α, ‖b α - a α‖ ≤ ε) :
    |sum R 1 p t 0 (R.chartWeightCM * b) - sum R 1 p t 0 (R.chartWeightCM * a)| ≤
        sum R 1 p t 0 (R.chartWeightCM * 1) * ε := by
  rw [sum, sum, sum, ← mul_sub, abs_mul, abs_of_pos (factor_pos R p ht),
    ← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun α _ => ?_)) (factor_pos R p ht).le
  rw [← R.chartRadialInsertion_sub _ _ _ hp, ResolutionAtlas.chartRadialInsertion,
    ResolutionAtlas.chartRadialInsertion, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (R.integrable_chartRadialInsertion _ _ _ hp _ _).abs
    ((R.integrable_chartRadialInsertion _ _ _ hp _ _).mul_const ε) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  let v := R.clamp α u
  have ha : |b α v - a α v| ≤ ε := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm (b α - a α) v).trans (he α)
  have hK : 0 ≤ (∏ j, u j ^ (2*R.k α j)) ^ p :=
    rpow_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hu.1 i) _) _
  have hw : 0 ≤ ∏ j, u j ^ (R.h α j : ℝ) :=
    Finset.prod_nonneg fun i _ => rpow_nonneg (hu.1 i) _
  have hw' := R.weight_nonneg α _ v.2
  simp only [Pi.mul_apply, Pi.one_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ResolutionAtlas.chartWeightCM_apply, mul_one, ← mul_sub, ← mul_assoc]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

/-- Signed continuous marks at arbitrary real effective sample sizes. -/
theorem tendsto_continuous (hp : 0 ≤ p) (a : R.ChartFunctions) :
    Tendsto (fun t => sum R 1 p t 0 (R.chartWeightCM * a)) atTop
      (𝓝 (Gamma (R.rlct+p) * projection R a)) := by
  let C := |Gamma (R.rlct+p) * projection R 1| + 1
  have hc : 0 < C := by unfold C; positivity
  have hh := (tendsto_marked R hp (one_bound R)).eventually_le_const
    (show Gamma (R.rlct+p) * projection R 1 < C by
      exact (le_abs_self _).trans_lt (lt_add_one _))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b, M, hb, he, hp'⟩ := approximate R a (div_pos (half_pos hε) hc)
  have h := tendsto_marked R hp hb
  rw [hp'] at h
  filter_upwards [hh, eventually_gt_atTop 1, (Metric.tendsto_nhds.mp h) _ (half_pos hε)]
    with t ht ht' hv
  refine (dist_triangle _ _ _).trans_lt (lt_of_le_of_lt (add_le_add_left ?_ _)
    (show ε/2 + dist (sum R 1 p t 0 (R.chartWeightCM * b)) _ < ε by linarith))
  rw [dist_comm, Real.dist_eq]
  exact (difference_bound R hp ht' he).trans
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (mul_div_cancel₀ _ hc.ne'))

namespace Cube

variable {b : ℝ} (k h : Fin d → ℕ)

/-- The monomial chart as a resolution in its own right. This
allows a change of density exponents without changing the loss. -/
def atlas (hk : ∃ i, 0 < k i) (hb : 0 < b) :
    ResolutionAtlas (normalCrossing k) (monomialWeight h) (cube d b) where
  ι := Unit
  b _ := b
  b_pos _ := hb
  k _ := k
  h _ := h
  active _ := hk
  g _ := id
  g_analytic _ := analyticOnNhd_id
  g_measurable _ := measurable_id
  g_mapsTo _ := mapsTo_id _
  monomial _ _ _ := rfl
  weight _ _ := 1
  weight_nonneg _ _ _ := zero_le_one
  weight_contDiffOn _ := contDiffOn_const
  χ _ := 1
  χ_measurable := measurable_const
  χ_nonneg _ := zero_le_one
  χ_le_one _ := le_rfl
  δ := 1
  δ_pos := one_pos
  χ_eq_one _ _ _ := rfl
  transport := by simp [monomialWeight]

variable (hk : ∃ i, 0 < k i) (hb : 0 < b)

theorem rlct : (atlas k h hk hb).rlct = monomialRlct k h hk := by
  exact Finset.inf'_const _ (monomialRlct k h hk)

theorem mult : (atlas k h hk hb).mult = monomialMultiplicity k h hk := by
  exact Finset.sup'_const _ (monomialMultiplicity k h hk)

/-- Signed radial insertion, with one real power on the loss. -/
def kernel (b p t : ℝ) (a : (Fin d → ℝ) → ℝ) :=
  ∫ u in cube d b, normalCrossing k u ^ p * exp (-(t * normalCrossing k u)) *
    monomialWeight h u * a u

theorem insertion {a : (Fin d → ℝ) → ℝ} (ha : ContinuousOn a (cube d b)) (t p : ℝ) :
    let S := atlas k h hk hb
    let A : S.ChartFunctions := fun _ => ⟨_, ha.domRestrict⟩
    kernel k h b p t a = S.chartRadialInsertion () 1 p t 0 (S.chartWeightCM () * A ()) := by
  intro S A
  unfold kernel ResolutionAtlas.chartRadialInsertion
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simp only [ContinuousMap.zero_apply, mul_one, mul_zero, add_zero, ContinuousMap.mul_apply,
    S.clamp_of_mem (α := ()) hu]
  change _ = _ * (1 * a u)
  rw [one_mul]
  rfl

include hb in
/-- A continuous mark has a limit at the monomial scale even when
its trace on the leading face is zero. -/
theorem convergence {a : (Fin d → ℝ) → ℝ} (ha : ContinuousOn a (cube d b))
    (hp : 0 ≤ p) :
    ∃ c : ℝ, Tendsto (fun t : ℝ => t ^ (monomialRlct k h hk + p) /
      log t ^ (monomialMultiplicity k h hk - 1) * kernel k h b p t a) atTop (𝓝 c) := by
  let S := atlas k h hk hb
  let A : S.ChartFunctions := fun _ => ⟨_, ha.domRestrict⟩
  refine ⟨_, (tendsto_continuous S hp A).congr fun t => ?_⟩
  rw [sum, factor, rlct k h hk hb, mult k h hk hb, insertion k h hk hb ha]
  change _ * (∑ α : Unit, S.chartRadialInsertion α 1 p t 0
    (S.chartWeightCM α * A α)) = _
  simp only [Fintype.sum_unique]
  rfl

/-- Increment a single density exponent. -/
def raise (i j : Fin d) := h j + if j = i then 1 else 0

theorem weight_raise (i : Fin d) (u : Fin d → ℝ) :
    monomialWeight (raise h i) u = monomialWeight h u * u i := by
  have hi : (∏ j, u j ^ (if j = i then 1 else (0:ℕ))) = u i := by
    have he (j : Fin d) : u j ^ (if j = i then 1 else (0:ℕ)) = if j = i then u j else 1 := by
      split <;> simp
    simp only [he, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp only [monomialWeight, raise, rpow_natCast, pow_add, Finset.prod_mul_distrib, hi]

variable {k h hk}

/-- Either λ increases or the pole order drops by exactly one. -/
theorem type_raise {i : Fin d} (hi : i ∈ criticalCoords k h hk) :
    monomialRlct k h hk < monomialRlct k (raise h i) hk ∨
      monomialRlct k (raise h i) hk = monomialRlct k h hk ∧
        monomialMultiplicity k (raise h i) hk + 1 = monomialMultiplicity k h hk := by
  have he (j) (hj : 0 < k j) :
      monomialRlct k h hk ≤ ((h j : ℝ)+1)/(2*k j) :=
    Finset.inf'_le (fun j => ((h j : ℝ)+1)/(2*k j)) (show j ∈
      Finset.univ.filter (fun j => 0 < k j) from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hle : monomialRlct k h hk ≤ monomialRlct k (raise h i) hk := by
    unfold monomialRlct
    apply Finset.le_inf'
    intro j hj
    refine (he j (Finset.mem_filter.mp hj).2).trans ?_
    dsimp only [raise]
    gcongr
    exact Nat.le_add_right _ _
  rcases hle.eq_or_lt with heq|hlt
  · refine .inr ⟨heq.symm, ?_⟩
    have he' : criticalCoords k (raise h i) hk = (criticalCoords k h hk).erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        have hk' := (Finset.mem_filter.mp hi).2.1
        have hs : monomialRlct k (raise h i) hk <
            ((raise h i i:ℝ)+1)/(2*k i) := by
          refine heq.symm.trans_lt ((he _ hk').trans_lt ?_)
          exact div_lt_div_of_pos_right (by simp [raise]) (by positivity)
        simp [criticalCoords, hs.ne']
      simp [criticalCoords, ← heq, raise, hj]
    rw [monomialMultiplicity, he']
    exact Finset.card_erase_add_one hi
  exact .inl hlt

/-- A density factor on a primary coordinate increases the RLCT
exactly at a simple pole. With several primary coordinates every
other one still attains the original ratio. -/
theorem strict_raise_iff {i : Fin d} (hi : i ∈ criticalCoords k h hk) :
    monomialRlct k h hk < monomialRlct k (raise h i) hk ↔
      monomialMultiplicity k h hk = 1 := by
  constructor
  · intro he
    apply Finset.card_eq_one.mpr
    refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, ?_⟩⟩
    intro j hj
    by_contra hji
    obtain ⟨hj', hj''⟩ := (Finset.mem_filter.mp hj).2
    have hle : monomialRlct k (raise h i) hk ≤ ((raise h i j : ℝ)+1)/(2*k j) :=
      Finset.inf'_le (fun l => ((raise h i l:ℝ)+1)/(2*k l))
        (show j ∈ Finset.univ.filter fun j => 0 < k j from
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
    rw [show raise h i j = h j by simp [raise, hji], hj''] at hle
    exact he.not_ge hle
  intro hm
  rcases type_raise hi with hlt|⟨_, hh⟩
  · exact hlt
  have hp : 0 < monomialMultiplicity k (raise h i) hk := by
    rw [← mult k (raise h i) hk one_pos]
    exact (atlas k (raise h i) hk one_pos).mult_pos
  omega

private theorem scale {lam μ : ℝ} {m r : ℕ} (p : ℝ) (hr : 1 ≤ r)
    (hl : lam < μ ∨ μ = lam ∧ r < m) :
    ∃ c : ℝ, Tendsto (fun t : ℝ =>
      log t * (t^(lam+p) / log t^(m-1)) / (t^(μ+p) / log t^(r-1))) atTop (𝓝 c) := by
  let a : ℝ := r - ((m-1:ℕ) : ℝ)
  have he : (fun t : ℝ => log t * (t^(lam+p) / log t^(m-1)) /
      (t^(μ+p) / log t^(r-1))) =ᶠ[atTop] fun t => log t ^ a / t ^ (μ-lam) := by
    filter_upwards [eventually_gt_atTop 1] with t ht
    have hp := zero_lt_one.trans ht
    have hv := log_pos ht
    rw [show a = (r:ℝ) - (↑(m-1:ℕ)) from rfl, rpow_sub hv, rpow_natCast,
      rpow_natCast, rpow_sub hp, rpow_add hp, rpow_add hp,
      show log t ^ r = log t^(r-1) * log t from
        (by rw [← pow_succ, Nat.sub_add_cancel hr])]
    field_simp
  rcases hl with h|⟨rfl, h⟩
  · exact ⟨0, ((isLittleO_log_rpow_rpow_atTop a (sub_pos.mpr h)).tendsto_div_nhds_zero).congr'
      he.symm⟩
  have h' : (r:ℝ) ≤ ↑(m-1:ℕ) := by exact_mod_cast (show r ≤ m-1 by omega)
  simp only [sub_self, Real.rpow_zero, div_one] at he
  rcases h'.eq_or_lt with h₀|h₀
  · simp only [a, h₀, sub_self, Real.rpow_zero] at he
    exact ⟨1, tendsto_const_nhds.congr' he.symm⟩
  exact ⟨0, ((tendsto_rpow_neg_atTop (sub_pos.mpr h₀)).comp tendsto_log_atTop).congr'
    (EventuallyEq.trans (.of_forall fun t => by simp [a]) he.symm)⟩

variable (k h hk)
include hb in
/-- A lower chart, multiplied by one logarithm, has a limit at
the global scale. This covers subleading charts as well as a drop
of the multiplicity within an essential chart. -/
theorem lower {a : (Fin d → ℝ) → ℝ} (ha : ContinuousOn a (cube d b))
    (hp : 0 ≤ p) {lam : ℝ} {m : ℕ}
    (hl : lam < monomialRlct k h hk ∨
      monomialRlct k h hk = lam ∧ monomialMultiplicity k h hk < m) :
    ∃ c : ℝ, Tendsto (fun t : ℝ => log t * (t^(lam+p) / log t^(m-1)) *
      kernel k h b p t a) atTop (𝓝 c) := by
  have hm : 1 ≤ monomialMultiplicity k h hk := by
    rw [← mult k h hk hb]
    exact (atlas k h hk hb).mult_pos
  obtain ⟨c, hc⟩ := convergence k h hk hb ha hp
  obtain ⟨d, hd⟩ := scale p hm hl
  refine ⟨_, (hd.mul hc).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hp' := zero_lt_one.trans ht
  have hv := log_pos ht
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

end Cube
end Rati.SLT.Phase.Radial
