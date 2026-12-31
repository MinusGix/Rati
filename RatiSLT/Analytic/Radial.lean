/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import SLT.FreeEnergy.Main
import SLT.FreeEnergy.QuantitativeApprox
import SLT.BayesGibbs.Weighted.GlobalTransport

/-!
# A quantitative estimate for signed radial insertions

The primary variables produce a power of log t. Adding the power
K^p changes the radial exponent by p and leaves the critical
coordinates unchanged. After scaling by t^(λ+p)/(log t)^(m-1),
the error is O(1/log t), uniformly over bounded fields and marks
with bounded primary Lipschitz constants. The effective size t is
real. This matters at t = n / log n.

We combine the quantitative block estimate of [Wat09, Theorem 4.9]
with the signed chart insertions of the Bayes/Gibbs theorem. Charts
with the same λ but lower multiplicity can use the entire error budget.
-/

noncomputable section
namespace Rati.SLT.Phase.Radial

open MeasureTheory Filter Topology Set Real SingularLearningTheory
open SingularLearningTheory.NormalCrossing

private theorem block_rate
    {r s : ℕ} {k : Fin (r + 1) → ℕ} {h : Fin (r + 1) → ℝ}
    {k' : Fin s → ℕ} {h' : Fin s → ℝ} {lam b β p M P : ℝ}
    (hk : ∀ j, 0 < k j) (hl : ∀ j, (h j + 1) / (2 * k j) = lam)
    (hl₀ : 0 < lam) (hs : ∀ j, 2 * k' j * lam < h' j + 1)
    (hb : 0 < b) (hβ : 0 < β) (hp : 0 ≤ p) (hm : 0 ≤ M) (hP : 0 ≤ P) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      ∀ ξ a : (Fin (r + 1) → ℝ) × (Fin s → ℝ) → ℝ,
      Measurable ξ → Measurable a →
      (∀ z ∈ cube (r + 1) b ×ˢ cube s b, |ξ z| ≤ M) →
      (∀ z ∈ cube (r + 1) b ×ˢ cube s b, |a z| ≤ P) →
      (∀ z ∈ cube (r + 1) b ×ˢ cube s b, |ξ z - ξ (0, z.2)| ≤ M * ∑ j, z.1 j) →
      (∀ z ∈ cube (r + 1) b ×ˢ cube s b, |a z - a (0, z.2)| ≤ P * ∑ j, z.1 j) →
      |t ^ (lam + p) / log t ^ r * blockIntegral k h k' h' b β p t ξ a -
        gammaConst k h lam b * ∫ v in cube s b,
          secondaryWeight k' h' lam v * a (0, v) * ∫ u in Ioi 0,
            u ^ (lam + p - 1) * exp (-(β * u) + β * √u * ξ (0, v))| ≤ C / log t := by
  have h₁ (j) : (h j + 2 * k j * p + 1) / (2 * k j) = lam + p := by
    have hd : 0 < 2 * (k j : ℝ) := by have := hk j; positivity
    rw [div_eq_iff hd.ne']
    linarith [(div_eq_iff hd.ne').mp (hl j)]
  have h₂ (j) : 2 * k' j * (lam + p) < h' j + 2 * k' j * p + 1 := by
    linarith [hs j]
  obtain ⟨C, _, hC⟩ := quantitative_approx hk h₁ (by positivity) h₂ hb hβ
  refine ⟨C * exp (β * M ^ 2 / 2) * (β * M * P + P + P), ?_⟩
  intro t ht ξ a hξ ha hx hy hx' hy'
  have ht' : 0 < t := by linarith
  have hlog : 0 < log t := log_pos (by linarith)
  have hv := hC ξ a M P M P hξ ha hm hP hx hy hx' hy' t ht
  have ht0 := rpow_pos_of_pos ht' (lam + p)
  have hscale : 0 < t ^ (lam + p) / log t ^ r := by positivity
  rw [blockIntegral_shift, ← frozenLimit_shift k h k' h' lam b β p
      (fun v => ξ (0, v)) (fun v => a (0, v))]
  have he := mul_le_mul_of_nonneg_left hv hscale.le
  rw [← abs_of_pos hscale, ← abs_mul, mul_sub, abs_of_pos hscale,
    ← mul_assoc (t ^ (lam + p) / log t ^ r) (log t ^ r / t ^ (lam + p)),
    div_mul_div_cancel₀ (by positivity : log t ^ r ≠ 0), div_self ht0.ne', one_mul] at he
  refine he.trans_eq ?_
  field_simp

/-- A gap of one unit of multiplicity saves one logarithm. Any
positive exponent gap absorbs an arbitrary power of log t. -/
private theorem lower_rate {lam μ : ℝ} {r s : ℕ} (hl : lam ≤ μ)
    (hm : μ = lam → s + 1 ≤ r) (p : ℝ) :
    ∀ᶠ t : ℝ in atTop, t ^ (lam + p) / log t ^ r *
      (log t ^ s / t ^ (μ + p)) ≤ 1 / log t := by
  rcases hl.eq_or_lt with h | h
  · subst μ
    filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1] with t ht hv
    have ht' := zero_lt_one.trans ht
    have hv' := zero_lt_one.trans_le hv
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hv', one_mul]
    rw [mul_assoc, ← pow_succ, mul_comm (log t ^ r)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (hm rfl)) (by positivity)
  have hlim : Tendsto (fun t => log t ^ (s + 1) / t ^ (μ - lam)) atTop (𝓝 0) :=
    by simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((s + 1 : ℕ) : ℝ) (sub_pos.mpr h)).tendsto_div_nhds_zero
  filter_upwards [hlim.eventually_le_const zero_lt_one, eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with t hc ht hv
  have ht' := zero_lt_one.trans ht
  have hv' := zero_lt_one.trans_le hv
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hv', one_mul,
    mul_assoc, ← pow_succ, mul_comm (log t ^ r)]
  have hp : log t ^ (s + 1) ≤ t ^ (μ - lam) := (div_le_one (by positivity)).mp hc
  calc
    _ ≤ t ^ (lam + p) * t ^ (μ - lam) := by gcongr
    _ = t ^ (μ + p) := by rw [← rpow_add ht']; congr 1; ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hv)

variable {d : ℕ} {K φ : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
  (R : ResolutionAtlas K φ W) {β p M P : ℝ}

/-- Uniform size and variation toward the primary face. -/
structure Bound (M : ℝ) (a : R.ChartFunctions) : Prop where
  nonneg : 0 ≤ M
  norm : ∀ α, ‖a α‖ ≤ M
  variation : ∀ α, ∀ u : cube d (R.b α), |a α u - a α (R.primaryZero α u)| ≤
    M * ∑ j ∈ R.primary α, (u : Fin d → ℝ) j

/-- Positive effective normalization including the insertion power. -/
def factor (p t : ℝ) := t ^ (R.rlct + p) / log t ^ (R.mult - 1)

theorem factor_pos (p : ℝ) {t : ℝ} (ht : 1 < t) : 0 < factor R p t :=
  div_pos (rpow_pos_of_pos (zero_lt_one.trans ht) _) (pow_pos (log_pos ht) _)

private theorem essential {α : R.ι} (ha : R.IsEssential α)
    (hβ : 0 < β) (hp : 0 ≤ p) (hm : 0 ≤ M) (hP : 0 ≤ P) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ∀ ξ a, Bound R M ξ → Bound R P a →
      |factor R p t * R.chartRadialInsertion α β p t (ξ α) (a α) -
        R.chartRadialLimit β p α (ξ α) (a α)| ≤ C / log t := by
  obtain ⟨r, e, f, hr⟩ := R.exists_blockData α
  have hk (i) := R.k_pos_of_mem_primary (e i).2
  have hl (i) := (R.ratio_eq_of_mem_primary (e i).2).trans ha.1
  have hs (i) : 2 * R.k α (f i) * R.rlct < (R.h α (f i) : ℝ) + 1 := by
    rw [← ha.1]
    exact R.two_mul_k_mul_chartRlct_lt_of_notMem_primary (f i).2
  obtain ⟨C, hC⟩ := block_rate hk hl R.rlct_pos hs (R.b_pos α) hβ hp hm hP
  refine ⟨C, fun t ht ξ a hξ ha' => ?_⟩
  have hmult : R.mult - 1 = r := by rw [← ha.2, ← hr, Nat.add_sub_cancel]
  rw [factor, hmult, R.chartRadialInsertion_eq_blockIntegral e f,
    R.chartRadialLimit_eq_block e f ha.1 hr]
  let T := MeasurableEquiv.blockEquiv e f
  have hmem : ∀ z ∈ cube (r + 1) (R.b α) ×ˢ cube (d - (r + 1)) (R.b α),
      T z ∈ cube d (R.b α) := fun z hz => by
    rw [← MeasurableEquiv.blockEquiv_preimage_cube e f] at hz
    exact hz
  refine hC t ht _ _ ((R.measurable_clamp_comp _).comp T.measurable)
    ((R.measurable_clamp_comp _).comp T.measurable)
    (fun _ _ => ?_) (fun _ _ => ?_) (fun z hz => ?_) (fun z hz => ?_)
  · exact (norm_eq_abs _).symm.le.trans ((ContinuousMap.norm_coe_le_norm _ _).trans (hξ.norm α))
  · exact (norm_eq_abs _).symm.le.trans ((ContinuousMap.norm_coe_le_norm _ _).trans (ha'.norm α))
  · rw [← R.primaryZero_blockEquiv e f z, R.clamp_of_mem (hmem z hz),
      ← R.sum_primary_blockEquiv e f z]
    exact hξ.variation α ⟨_, hmem z hz⟩
  · rw [← R.primaryZero_blockEquiv e f z, R.clamp_of_mem (hmem z hz),
      ← R.sum_primary_blockEquiv e f z]
    exact ha'.variation α ⟨_, hmem z hz⟩

private theorem nonessential {α : R.ι} (ha : ¬ R.IsEssential α)
    (hβ : 0 < β) (hp : 0 ≤ p) (M : ℝ) (hP : 0 ≤ P) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ ξ a, Bound R M ξ → Bound R P a →
      |factor R p t * R.chartRadialInsertion α β p t (ξ α) (a α)| ≤ C / log t := by
  obtain ⟨r, e, f, hr⟩ := R.exists_blockData α
  have hk (i) := R.k_pos_of_mem_primary (e i).2
  have hl (i) := R.ratio_eq_of_mem_primary (e i).2
  have hs (i) := R.two_mul_k_mul_chartRlct_lt_of_notMem_primary (f i).2
  have hb := R.b_pos α
  obtain ⟨_, _, C, hc, hC⟩ := blockIntegral_bounds hk hl (R.chartRlct_pos α) hs hb hβ hp
  have hmul : R.chartRlct α = R.rlct → r + 1 ≤ R.mult - 1 := by
    intro he
    rcases (R.not_isEssential_iff α).mp ha with h | h
    · exact (h.ne' he).elim
    · omega
  let T := MeasurableEquiv.blockEquiv e f
  let D := C * exp (β * M ^ 2 / 2) * P
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D, ?_⟩
  filter_upwards [lower_rate (R.rlct_le_chartRlct α) hmul p, eventually_ge_atTop 2]
    with t ht ht' ξ a hξ ha'
  have hξm := (R.measurable_clamp_comp (ξ α)).comp T.measurable
  have hξ' : ∀ z ∈ cube (r + 1) (R.b α) ×ˢ cube (d - (r + 1)) (R.b α),
      |ξ α (R.clamp α (T z))| ≤ M := fun _ _ =>
    (norm_eq_abs _).symm.le.trans ((ContinuousMap.norm_coe_le_norm _ _).trans (hξ.norm α))
  have ha'' : ∀ z ∈ cube (r + 1) (R.b α) ×ˢ cube (d - (r + 1)) (R.b α),
      |a α (R.clamp α (T z))| ≤ P := fun _ _ =>
    (norm_eq_abs _).symm.le.trans ((ContinuousMap.norm_coe_le_norm _ _).trans (ha'.norm α))
  have hh (i) : (-1 : ℝ) < (R.h α (e i) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (R.h α (e i))]
  have hh' (i) : (-1 : ℝ) < (R.h α (f i) : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have hle := abs_blockIntegral_le_const_amplitude (fun i => R.k α (e i))
    (fun i => R.k α (f i)) hh hh' hb hβ.le hp (by linarith : 0 ≤ t) hP hξm hξ' ha''
  have hz := (hC _ (fun _ => P) M 0 P hξm measurable_const le_rfl hξ'
    (fun _ _ => hP) (fun _ _ => le_rfl) t ht').2
  have hF := factor_pos R p (by linarith : 1 < t)
  rw [R.chartRadialInsertion_eq_blockIntegral e f, abs_mul, abs_of_pos hF]
  refine (mul_le_mul_of_nonneg_left (hle.trans hz) hF.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hd |>.trans_eq (by ring))
  unfold factor D
  exact le_of_eq (by ring)

open scoped Classical in
private theorem local_rate (α : R.ι) (hβ : 0 < β) (hp : 0 ≤ p) (hm : 0 ≤ M) (hP : 0 ≤ P) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ ξ a, Bound R M ξ → Bound R P a →
      |factor R p t * R.chartRadialInsertion α β p t (ξ α) (a α) -
        (if R.IsEssential α then R.chartRadialLimit β p α (ξ α) (a α) else 0)| ≤ C / log t := by
  by_cases ha : R.IsEssential α
  · obtain ⟨C, hC⟩ := essential R ha hβ hp hm hP
    simpa only [ite_eq_left ha] using
      (show ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ ξ a, Bound R M ξ → Bound R P a →
        |factor R p t * R.chartRadialInsertion α β p t (ξ α) (a α) -
          R.chartRadialLimit β p α (ξ α) (a α)| ≤ C / log t from
        ⟨C, (eventually_ge_atTop 2).mono hC⟩)
  simp only [ite_eq_right ha, sub_zero]
  exact nonessential R ha hβ hp M hP

/-- The scaled insertion, summed over a resolved atlas. The amplitude
already includes the local prior weight. -/
def sum (β p t : ℝ) (ξ a : R.ChartFunctions) :=
  factor R p t * ∑ α, R.chartRadialInsertion α β p t (ξ α) (a α)

open scoped Classical in
def limit (β p : ℝ) (ξ a : R.ChartFunctions) :=
  ∑ α, if R.IsEssential α then R.chartRadialLimit β p α (ξ α) (a α) else 0

/-- Quantitative replacement by the primary-face integral, simultaneously
for all fields and signed amplitudes with the given bounds. -/
theorem rate (hβ : 0 < β) (hp : 0 ≤ p) (hm : 0 ≤ M) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ ξ a, Bound R M ξ → Bound R P a →
      |sum R β p t ξ a - limit R β p ξ a| ≤ C / log t := by
  choose c hc using fun α => local_rate R α hβ hp hm hP
  refine ⟨|∑ α, c α|, abs_nonneg _, ?_⟩
  filter_upwards [eventually_all.mpr hc, eventually_gt_atTop 1] with t ht ht' ξ a hx ha
  rw [sum, limit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => ht i ξ a hx ha)).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (le_abs_self _) (log_pos ht').le

/-- Chart weights and marks can be bounded separately. -/
theorem Bound.mul {R : ResolutionAtlas K φ W} {a b : R.ChartFunctions}
    (ha : Bound R M a) (hb : Bound R P b) :
    Bound R (P * M + M * P) (a * b) where
  nonneg := add_nonneg (mul_nonneg hb.nonneg ha.nonneg) (mul_nonneg ha.nonneg hb.nonneg)
  norm α := by
    rw [Pi.mul_apply]
    exact (norm_mul_le _ _).trans ((mul_le_mul (ha.norm α) (hb.norm α) (norm_nonneg _)
      ha.nonneg).trans (le_add_of_nonneg_left (mul_nonneg hb.nonneg ha.nonneg)))
  variation α := marked_amplitude_primary_bound («π» := fun u => R.primaryZero α u)
    (w := a α) (a := b α)
    (fun u => (norm_eq_abs _).symm.le.trans
      ((ContinuousMap.norm_coe_le_norm _ u).trans (ha.norm α)))
    (fun u => (norm_eq_abs _).symm.le.trans
      ((ContinuousMap.norm_coe_le_norm _ u).trans (hb.norm α)))
    (ha.variation α) (hb.variation α) ha.nonneg hb.nonneg

theorem weight_bound : ∃ M, Bound R M R.chartWeightCM := by
  choose L hL using R.exists_lipschitzOnWith_weight
  let M (α : R.ι) := ‖R.chartWeightCM α‖ + L α
  have hp (α) : 0 ≤ M α := by unfold M; positivity
  have hs (α) := Finset.single_le_sum (f := M) (fun j _ => hp j) (Finset.mem_univ α)
  refine ⟨∑ α, M α, Finset.sum_nonneg fun α _ => hp α, fun α => ?_, fun α u => ?_⟩
  · exact (le_add_of_nonneg_right (NNReal.coe_nonneg (L α))).trans (hs α)
  exact (R.weight_sub_primaryZero_le (hL α) u.2).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hs α))
    (Finset.sum_nonneg fun j _ => u.2.1 j))

theorem Bound.zero (hM : 0 ≤ M) : Bound R M 0 where
  nonneg := hM
  norm α := by simpa using hM
  variation α u := by
    simp only [Pi.zero_apply, ContinuousMap.zero_apply, sub_self, abs_zero]
    exact mul_nonneg hM (Finset.sum_nonneg fun j _ => u.2.1 j)

/-- A uniform bound on a marked term, with the geometry and prior
absorbed in the constant. -/
theorem marked_rate (hβ : 0 < β) (hp : 0 ≤ p) (hm : 0 ≤ M) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ ξ a, Bound R M ξ → Bound R P a →
      |sum R β p t ξ (R.chartWeightCM * a) - limit R β p ξ (R.chartWeightCM * a)| ≤
        C / log t := by
  obtain ⟨W, hW⟩ := weight_bound R
  obtain ⟨C, hc, hC⟩ := rate R hβ hp hm (show 0 ≤ P * W + W * P from
    add_nonneg (mul_nonneg hP hW.nonneg) (mul_nonneg hW.nonneg hP))
  refine ⟨C, hc, ?_⟩
  filter_upwards [hC] with t ht ξ a hx ha
  exact ht ξ _ hx (hW.mul ha)

theorem one_bound : Bound R 1 1 where
  nonneg := one_pos.le
  norm α := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    simp
  variation α u := by
    simp only [Pi.one_apply, ContinuousMap.one_apply, sub_self, abs_zero, one_mul]
    exact Finset.sum_nonneg fun j _ => u.2.1 j

/-- Without an insertion, the limit is exactly the vendored stochastic
integral functional. -/
theorem partition_limit (β : ℝ) (ξ : R.ChartFunctions) :
    limit R β 0 ξ R.chartWeightCM = R.limitFunctional β ξ := by
  simp only [limit, ResolutionAtlas.limitFunctional, ResolutionAtlas.chartRadialLimit,
    ResolutionAtlas.chartLimit, ResolutionAtlas.chartWeightCM_apply, add_zero]

/-! ## Trace on the essential primary faces -/

def component (α : R.ι) (a : R.ChartFunctions) :=
  R.chartGamma α / R.b α ^ R.chartMult α * ∫ v in cube d (R.b α),
    R.traceWeight α v * a α (R.primaryZero α v)

open scoped Classical in
/-- The trace is independent of the radial power p. -/
def trace (a : R.ChartFunctions) :=
  ∑ α, if R.IsEssential α then component R α a else 0

theorem integrable (α : R.ι) (a : R.ChartFunctions) :
    IntegrableOn (fun v => R.traceWeight α v * a α (R.primaryZero α v)) (cube d (R.b α)) := by
  exact ((R.integrableOn_traceWeight α).bdd_mul (c := ‖a α‖)
    ((a α).continuous.comp (R.continuous_primaryZero α)).aestronglyMeasurable
    (Eventually.of_forall fun _ => ContinuousMap.norm_coe_le_norm _ _)).congr
      (Eventually.of_forall fun _ => mul_comm _ _)

theorem trace_add (a b : R.ChartFunctions) : trace R (a + b) = trace R a + trace R b := by
  rw [trace, trace, trace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases he : R.IsEssential α
  · simp only [ite_eq_left he, component, Pi.add_apply, ContinuousMap.add_apply, mul_add,
      integral_add (integrable R α a) (integrable R α b)]
  simp [he]

theorem trace_smul (c : ℝ) (a : R.ChartFunctions) : trace R (c • a) = c * trace R a := by
  rw [trace, trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases he : R.IsEssential α
  · simp only [ite_eq_left he, component, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      mul_left_comm _ c, integral_const_mul]
  simp [he]

theorem trace_nonneg_on_faces {a : R.ChartFunctions}
    (ha : ∀ α v, 0 ≤ a α (R.primaryZero α v)) : 0 ≤ trace R a := by
  refine Finset.sum_nonneg fun α _ => ?_
  split
  · exact mul_nonneg (div_nonneg (R.chartGamma_pos α).le
      (pow_nonneg (R.b_pos α).le _))
      (setIntegral_nonneg measurableSet_Icc fun v hv =>
        mul_nonneg (R.traceWeight_nonneg α hv) (ha _ _))
  exact le_rfl

theorem trace_nonneg {a : R.ChartFunctions} (ha : ∀ α u, 0 ≤ a α u) : 0 ≤ trace R a :=
  trace_nonneg_on_faces R fun α _ => ha α _

theorem trace_bound (a : R.ChartFunctions) : |trace R a| ≤ trace R 1 * ‖a‖ := by
  have hneg := trace_nonneg R (a := ‖a‖ • (1 : R.ChartFunctions) + a) fun α u => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    have hv := (ContinuousMap.norm_coe_le_norm (a α) u).trans (norm_le_pi_norm a α)
    rw [norm_eq_abs] at hv
    linarith [(abs_le.mp hv).1]
  have hpos := trace_nonneg R (a := ‖a‖ • (1 : R.ChartFunctions) + (-1 : ℝ) • a)
    fun α u => by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
      have hv := (ContinuousMap.norm_coe_le_norm (a α) u).trans (norm_le_pi_norm a α)
      rw [norm_eq_abs] at hv
      linarith [(abs_le.mp hv).2]
  rw [trace_add, trace_smul] at hneg
  rw [trace_add, trace_smul, trace_smul] at hpos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The coefficient of the linear response is a bounded linear
functional even for continuous fields with no derivative control. -/
def projection : R.ChartFunctions →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := trace R
       map_add' := trace_add R
       map_smul' := fun c a => trace_smul R c a } : R.ChartFunctions →ₗ[ℝ] ℝ)
    (trace R 1) (fun a => (norm_eq_abs _).le.trans (trace_bound R a))

theorem projection_apply (a : R.ChartFunctions) : projection R a = trace R a := rfl

theorem projection_mono {a b : R.ChartFunctions}
    (h : ∀ α v, a α (R.primaryZero α v) ≤ b α (R.primaryZero α v)) :
    projection R a ≤ projection R b := by
  rw [← sub_nonneg, ← map_sub, projection_apply]
  exact trace_nonneg_on_faces R fun α v => sub_nonneg.mpr (h α v)

theorem projection_sq (hp : 0 < projection R 1) (a : R.ChartFunctions) :
    (projection R a) ^ 2 ≤ projection R 1 * projection R (a ^ 2) := by
  let m := projection R a / projection R 1
  have he : m * projection R 1 = projection R a := div_mul_cancel₀ _ hp.ne'
  have h : projection R ((2*m) • a - (m ^ 2) • (1 : R.ChartFunctions)) ≤
      projection R (a ^ 2) := by
    refine projection_mono R fun α v => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, Pi.pow_apply,
      ContinuousMap.pow_apply]
    nlinarith [sq_nonneg (a α (R.primaryZero α v) - m)]
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  have h₁ : m * projection R a ≤ projection R (a ^ 2) := by
    linarith only [h, congrArg (m * ·) he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hp.le)
  exact le_of_eq (by rw [← mul_assoc, mul_comm _ m, he, sq])

/-- At zero fluctuation the radial integral separates. -/
theorem gamma_limit (hp : 0 ≤ p) (a : R.ChartFunctions) :
    limit R 1 p 0 (R.chartWeightCM * a) = Gamma (R.rlct + p) * projection R a := by
  have hΓ : (∫ t in Ioi 0, t ^ (R.rlct + p - 1) * exp (-t)) = Gamma (R.rlct + p) := by
    rw [Gamma_eq_integral (add_pos_of_pos_of_nonneg R.rlct_pos hp)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm _ _
  rw [limit, projection_apply, trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases he : R.IsEssential α
  · simp only [ite_eq_left he, ResolutionAtlas.chartRadialLimit, Pi.mul_apply, Pi.zero_apply,
      ContinuousMap.mul_apply, ContinuousMap.zero_apply, ResolutionAtlas.chartWeightCM_apply,
      one_mul, mul_zero, add_zero, hΓ, component, ResolutionAtlas.traceWeight, ← mul_assoc,
      integral_mul_const]
    ring
  simp [he]

theorem partition_zero : R.limitFunctional 1 0 = Gamma R.rlct * projection R 1 := by
  simpa only [mul_one, add_zero, partition_limit] using gamma_limit R (le_refl 0) 1

end Rati.SLT.Phase.Radial
