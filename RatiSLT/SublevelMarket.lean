/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Sublevel
import RatiSLT.Phase.Exchangeability

/-!
# Sublevel geometry of disclosure markets

The denominator has a Watanabe volume law. The numerator only needs
finite mass. In particular the cost tilt may be flat to all orders at
the optimum or have no power-log volume exponents at all.

At exponential precisions a one-step inequality absorbs the tail of
the Gibbs kernel into the preceding term. Grouping the dates of a
polynomial calendar by these precisions then gives a necessary and
sufficient sublevel test for the actual series of discounts.
-/

noncomputable section

namespace Rati.SLT.Sublevel

open Filter MeasureTheory Real Set Asymptotics Topology SingularLearningTheory Disclosure
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {S : Set X}
  {K g : X → ℝ} {s t l m r a b : ℝ}

theorem weight_shift (s t : ℝ) (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, weight s t (n + d) ≤ C * weight s t n := by
  have hh : Tendsto (fun n : ℕ => (↑(n+d) : ℝ) / n) atTop (𝓝 1) := by
    have hu := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (d : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_add, add_div, div_self (by positivity : (n : ℝ) ≠ 0)]
  have ht := (continuousAt_rpow_const 1 (-t) (.inl one_ne_zero)).tendsto.comp hh
  rw [one_rpow] at ht
  refine ⟨exp (s * d) * 2, by positivity, ?_⟩
  filter_upwards [ht.eventually_lt_const one_lt_two, eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n : ℝ) := by positivity
  simp only [Function.comp_def, Real.div_rpow (by positivity : 0 ≤ (↑(n+d) : ℝ)) hp.le] at hn
  rw [div_lt_iff₀ (by positivity)] at hn
  unfold weight
  refine le_trans (mul_le_mul_of_nonneg_left hn.le (exp_pos _).le) ?_
  rw [Nat.cast_add, mul_add, exp_add]
  exact le_of_eq (by ring)

private theorem absorb {U Y : ℕ → ℝ} (hu : ∀ n, 0 ≤ U n) (hy : ∀ n, 0 ≤ Y n)
    (hs : Summable Y) (h : ∀ᶠ n in atTop, U (n + 1) ≤ Y n + U n / 2) : Summable U := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  let f := fun n => U (n + k)
  let g := fun n => Y (n + k)
  have ht : Summable g := (summable_nat_add_iff k).mpr hs
  refine (summable_nat_add_iff k).mp (summable_of_sum_range_le (fun _ => hu _)
    (c := 2 * (f 0 + ∑' n, g n)) ?_)
  intro N
  have hl : ∑ n ∈ Finset.range N, f (n+1) ≤ ∑ n ∈ Finset.range N, (g n + f n / 2) := by
    refine Finset.sum_le_sum fun n _ => ?_
    simpa only [f, g, add_right_comm n 1 k] using hk (n+k) (by omega)
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hl
  have he := (Finset.sum_range_succ' f N).symm.trans (Finset.sum_range_succ f N)
  have hn : 0 ≤ f N := hu _
  have hh := ht.sum_le_tsum (Finset.range N) (fun _ _ => hy _)
  change ∑ n ∈ Finset.range N, f n ≤ _
  linarith

/-- A finite nonnegative loss experiment, with no regularity
condition on its sublevel volumes. -/
structure Data (ν : Measure X) (S : Set X) (K : X → ℝ) : Prop where
  region : MeasurableSet S
  finite : ν S ≠ ⊤
  measurable : Measurable K
  nonneg : ∀ x ∈ S, 0 ≤ K x

namespace Data

variable (h : Data ν S K)
include h

/-- The prior inside the unit-energy sublevel contributes at
least exp(-a) times its mass. -/
theorem lower (ha : 0 < a) (n : ℕ) :
    sublevelVol ν S K (radius n) ≤ exp a * laplaceIntegral ν S K (a * exp n) := by
  let A := {x | K x ≤ radius n}
  have hm : MeasurableSet A := measurableSet_le h.measurable measurable_const
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using h.finite.lt_top⟩
  have hi := kernel h.region h.finite h.measurable h.nonneg
    (show 0 ≤ a * exp n by positivity)
  have he : sublevelVol ν S K (radius n) = ∫ x in S, A.indicator (fun _ => (1 : ℝ)) x ∂ν := by
    rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [he, laplaceIntegral, ← integral_const_mul]
  refine integral_mono ((integrable_const _).indicator hm) (hi.const_mul _) fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, ← exp_add, one_le_exp_iff, ← sub_eq_add_neg, sub_nonneg]
    have hu := mul_le_mul_of_nonneg_left (show K x ≤ radius n from hx)
      (show 0 ≤ a * exp n by positivity)
    rwa [radius, exp_neg, mul_assoc _ _ (exp ↑n)⁻¹, mul_inv_cancel₀ (exp_pos _).ne', mul_one] at hu
  rw [indicator_of_notMem hx]
  exact (mul_pos (exp_pos _) (exp_pos _)).le

/-- Split the next kernel at a coarser threshold. On its complement
the ratio of consecutive kernels is exponentially small in exp d. -/
theorem step (ha : 0 < a) (n d : ℕ) :
    laplaceIntegral ν S K (a * exp (↑(n + d + 1) : ℝ)) ≤ sublevelVol ν S K (radius n) +
      exp (-(a * (exp 1 - 1) * exp d)) * laplaceIntegral ν S K (a * exp (↑(n + d) : ℝ)) := by
  let A := {x | K x ≤ radius n}
  have hm : MeasurableSet A := measurableSet_le h.measurable measurable_const
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using h.finite.lt_top⟩
  have hi (k : ℕ) := kernel h.region h.finite h.measurable h.nonneg
    (show 0 ≤ a * exp k by positivity)
  have he : sublevelVol ν S K (radius n) = ∫ x in S, A.indicator (fun _ => (1 : ℝ)) x ∂ν := by
    rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [he, laplaceIntegral, laplaceIntegral, ← integral_const_mul,
    ← integral_add ((integrable_const _).indicator hm) ((hi _).const_mul _)]
  refine setIntegral_mono_on (hi _) (((integrable_const _).indicator hm).add
    ((hi _).const_mul _)) h.region fun x hx => ?_
  by_cases hu : x ∈ A
  · rw [indicator_of_mem hu]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_pos (exp_pos _) (exp_pos _)).le)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_pos ha (exp_pos _)).le (h.nonneg x hx)))
  rw [indicator_of_notMem hu, zero_add, ← exp_add, exp_le_exp]
  have hp := mul_pos (mul_pos (mul_pos ha
    (sub_pos.mpr (one_lt_exp_iff.mpr one_pos))) (exp_pos (n : ℝ))) (exp_pos (d : ℝ))
  have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hu : radius n ≤ K x) hp.le
  rw [radius, exp_neg, mul_right_comm _ (exp (d : ℝ)), mul_assoc _ (exp (n : ℝ)) (exp ↑n)⁻¹,
    mul_inv_cancel₀ (exp_pos _).ne', mul_one] at hh
  rw [Nat.cast_succ, Nat.cast_add, exp_add, exp_add]
  linarith

/-- Soft and hard tests have exactly the same finite-budget
region. This holds for any real weights s, t, including the endpoint
itself, with no volume or doubling assumption. -/
theorem soft_iff (ha : 0 < a) (s t : ℝ) :
    Summable (fun k : ℕ => weight s t k * laplaceIntegral ν S K (a * exp k)) ↔
      Bounded ν S K s t := by
  rw [bounded_iff]
  let U := fun k => weight s t k * laplaceIntegral ν S K (a * exp k)
  let H := fun k => weight s t k * sublevelVol ν S K (radius k)
  have hu (k) : 0 ≤ U k := mul_nonneg (weight_nonneg _ _ _) (laplace_ge ..)
  have hh (k) : 0 ≤ H k := mul_nonneg (weight_nonneg _ _ _) (sublevelVol_nonneg ..)
  change Summable U ↔ Summable H
  constructor
  · intro hs
    refine Summable.of_nonneg_of_le hh (fun k => ?_) (hs.mul_left (exp a))
    unfold U H
    rw [mul_left_comm (exp a)]
    exact mul_le_mul_of_nonneg_left (h.lower ha k) (weight_nonneg _ _ _)
  intro hs
  obtain ⟨B, hB, hb⟩ := weight_shift s t 1
  have hl := (tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (mul_pos ha (sub_pos.mpr (one_lt_exp_iff.mpr one_pos))))).const_mul B
  rw [mul_zero] at hl
  obtain ⟨d, hd⟩ := (hl.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)).exists
  simp only [Function.comp_def] at hd
  obtain ⟨A, hA, he⟩ := weight_shift s t (d + 1)
  apply (summable_nat_add_iff d).mp
  refine absorb (fun _ => hu _) (fun _ => mul_nonneg hA.le (hh _)) (hs.mul_left A) ?_
  filter_upwards [he, (tendsto_add_atTop_nat d).eventually hb] with n he' hb'
  rw [add_right_comm n 1 d]
  rw [← add_assoc] at he'
  unfold U H
  refine (mul_le_mul_of_nonneg_left (h.step ha n d) (weight_nonneg _ _ _)).trans ?_
  rw [mul_add, ← mul_assoc A, ← mul_assoc _ (exp _),
    show ∀ x : ℝ, x / 2 = 1/2*x from fun x => by ring]
  refine add_le_add (mul_le_mul_of_nonneg_right he' (sublevelVol_nonneg ..)) ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (laplace_ge ..)
  refine le_trans (mul_le_mul_of_nonneg_right hb' (exp_pos _).le) ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hd.le (weight_nonneg _ _ _)

end Data

/-- Dates split according to the integer part of log(nʳ). -/
def cut (r : ℝ) (k : ℕ) := ⌈exp (r⁻¹ * k)⌉₊

def block (r : ℝ) (k : ℕ) := Finset.Ico (cut r k) (cut r (k + 1))

theorem cut_mono (hr : 0 < r) : Monotone (cut r) := fun _ _ h =>
  Nat.ceil_mono <| exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr h) (inv_pos.mpr hr).le

theorem block_range (hr : 0 < r) {k n : ℕ} (h : n ∈ block r k) :
    exp k ≤ (n : ℝ)^r ∧ (n : ℝ)^r ≤ exp 1 * exp k := by
  obtain ⟨hn, hn'⟩ := Finset.mem_Ico.mp h
  have hl := rpow_le_rpow (exp_pos _).le (Nat.ceil_le.mp hn) hr.le
  have hu := rpow_le_rpow (Nat.cast_nonneg (α := ℝ) n) (Nat.lt_ceil.mp hn').le hr.le
  rw [rpow_def_of_pos (exp_pos _), log_exp, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul] at hl
  rw [rpow_def_of_pos (exp_pos _), log_exp, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul,
    Nat.cast_succ, add_comm, exp_add] at hu
  exact ⟨hl, hu⟩

theorem block_size (hr : 0 < r) :
    (fun k => ((block r k).card : ℝ)) =Θ[atTop] (fun k => exp (r⁻¹ * k)) := by
  have h := inv_pos.mpr hr
  have hp : 0 < exp r⁻¹ - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he (k : ℕ) :
      (exp r⁻¹ - 1) * exp (r⁻¹ * k) - 1 ≤ ((block r k).card : ℝ) ∧
      ((block r k).card : ℝ) ≤ (exp r⁻¹ - 1) * exp (r⁻¹ * k) + 1 := by
    rw [block, Nat.card_Ico, Nat.cast_sub (cut_mono hr (Nat.le_succ _))]
    have hb (j : ℕ) : exp (r⁻¹ * j) ≤ (cut r j : ℝ) ∧
        (cut r j : ℝ) < exp (r⁻¹ * j) + 1 :=
      ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (exp_pos _).le⟩
    have hu := hb (k+1)
    rw [Nat.cast_succ, mul_add, mul_one, exp_add] at hu
    constructor <;> linarith [hb k]
  constructor
  · refine IsBigO.of_bound (exp r⁻¹) <| Eventually.of_forall fun k => ?_
    rw [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (exp_pos _).le]
    linarith [(he k).2, one_le_exp_iff.mpr (mul_nonneg h.le (Nat.cast_nonneg k))]
  · refine IsBigO.of_bound (2 / (exp r⁻¹ - 1)) ?_
    filter_upwards [(tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h)
      ).eventually_ge_atTop (2 / (exp r⁻¹ - 1))] with k hk
    rw [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (exp_pos _).le,
      div_mul_eq_mul_div, le_div_iff₀ hp]
    change 2 / (exp r⁻¹ - 1) ≤ exp (r⁻¹ * (k : ℝ)) at hk
    rw [div_le_iff₀ hp] at hk
    linarith [(he k).1]

theorem summable_blocks (hr : 0 < r) {y : ℕ → ℝ} (hy : ∀ n, 0 ≤ y n) :
    Summable y ↔ Summable (fun k => ∑ n ∈ block r k, y n) := by
  let f := fun N => ∑ n ∈ Finset.range N, y n
  have hf : Monotone f := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono h) (fun _ _ _ => hy _)
  have he (N) :
      ∑ k ∈ Finset.range N, ∑ n ∈ block r k, y n = f (cut r N) - f (cut r 0) := by
    refine Eq.trans ?_ (Finset.sum_range_sub (fun k => f (cut r k)) N)
    exact Finset.sum_congr rfl fun k _ => Finset.sum_Ico_eq_sub y (cut_mono hr (Nat.le_succ k))
  have hb k : 0 ≤ ∑ n ∈ block r k, y n := Finset.sum_nonneg fun _ _ => hy _
  constructor
  · intro hs
    refine summable_of_sum_range_le hb (c := (∑' n, y n) - f (cut r 0)) fun N => ?_
    rw [he]
    exact sub_le_sub (hs.sum_le_tsum _ fun _ _ => hy _) le_rfl
  intro hs
  have ht : Tendsto (cut r) atTop atTop := tendsto_nat_ceil_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (inv_pos.mpr hr)))
  refine summable_of_sum_range_le hy
    (c := (∑' k, ∑ n ∈ block r k, y n) + f (cut r 0)) fun N => ?_
  obtain ⟨k, hk⟩ := (ht.eventually_ge_atTop N).exists
  refine (hf hk).trans ?_
  rw [← sub_le_iff_le_add, ← he]
  exact hs.sum_le_tsum _ fun _ _ => hb _


/- Calendars with different numerator and denominator experiments
and different constant temperatures. This covers comparisons with a
different reference basin after the common empirical fit cancels. -/
variable {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} {T : Set Y} {L : Y → ℝ}

def ratio (ν : Measure X) (S : Set X) (K : X → ℝ) (ρ : Measure Y) (T : Set Y)
    (L : Y → ℝ) (r a b : ℝ) (n : ℕ) :=
  laplaceIntegral ν S K (a * (n : ℝ)^r) / laplaceIntegral ρ T L (b * (n : ℝ)^r)

theorem ratio_nonneg (ν : Measure X) (S : Set X) (K : X → ℝ) (ρ : Measure Y) (T : Set Y)
    (L : Y → ℝ) (r a b : ℝ) (n : ℕ) : 0 ≤ ratio ν S K ρ T L r a b n :=
  div_nonneg (laplace_ge ..) (laplace_ge ..)

/-- Total exposure in each geometric range of effective sample sizes.
All dates give order (1/r,0). One date per range gives (0,0). -/
def Exposure (r : ℝ) (w : Pay) (x y : ℝ) :=
  (fun k => ∑ n ∈ block r k, w n) =Θ[atTop] weight x y

theorem daily (hr : 0 < r) : Exposure r (fun _ => 1) r⁻¹ 0 := by
  unfold Exposure weight
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, neg_zero, rpow_zero]
    using block_size hr

variable {w : Pay} {x y : ℝ}

theorem block_weight (v : Volume ρ T L l m) (hw : Exposure r w x y) (hb : 0 < b) :
    (fun k => (∑ n ∈ block r k, w n) / laplaceIntegral ρ T L (b * exp k)) =Θ[atTop]
      weight (l + x) (m - 1 + y) := by
  have he : Tendsto (fun k : ℕ => exp k) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hd : (fun k : ℕ => laplaceIntegral ρ T L (b * exp k)) =Θ[atTop]
      (fun k : ℕ => laplaceIntegral ρ T L (exp k)) := by
    constructor
    · obtain ⟨C, _, hc⟩ := v.dilation (inv_pos.mpr hb)
      refine IsBigO.of_bound C ?_
      filter_upwards [(he.const_mul_atTop hb).eventually hc] with k hk
      rw [inv_mul_cancel_left₀ hb.ne'] at hk
      rwa [norm_of_nonneg (laplace_ge ..), norm_of_nonneg (laplace_ge ..)]
    obtain ⟨C, _, hc⟩ := v.dilation hb
    refine IsBigO.of_bound C ?_
    filter_upwards [he.eventually hc] with k hk
    rwa [norm_of_nonneg (laplace_ge ..), norm_of_nonneg (laplace_ge ..)]
  have hl := v.law.laplace_isTheta v.measurable.aemeasurable
    ((ae_restrict_mem v.region).mono v.nonneg) v.finite
  refine (hw.div (hd.trans (hl.comp_tendsto he))).trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hp : 0 < (k : ℝ) := by positivity
  rw [Function.comp_apply, laplaceScale, rpow_def_of_pos (exp_pos _), log_exp, weight, weight,
    mul_div_mul_comm, ← rpow_sub hp, ← exp_sub, show x * k - k * -l = (l + x) * k by ring,
    show -y - (m - 1) = -(m - 1 + y) by ring]

private def blockCharge (ν : Measure X) (S : Set X) (K : X → ℝ) (ρ : Measure Y)
    (T : Set Y) (L : Y → ℝ) (r a b : ℝ) (w : Pay) (k : ℕ) :=
  (∑ n ∈ block r k, w n) / laplaceIntegral ρ T L (b * exp k) *
    laplaceIntegral ν S K (a * exp k)

private theorem blockCharge_iff (v : Volume ρ T L l m) (hw : Exposure r w x y)
    (ν : Measure X) (S : Set X) (K : X → ℝ) (a : ℝ) (hb : 0 < b) (z : Pay) :
    Summable (fun k => z k * blockCharge ν S K ρ T L r a b w k) ↔
      Summable (fun k => z k * (weight (l+x) (m-1+y) k * laplaceIntegral ν S K (a * exp k))) :=
  ((isTheta_refl z atTop).mul ((block_weight v hw hb).mul (isTheta_refl
    (fun k : ℕ => laplaceIntegral ν S K (a * exp k)) atTop))).summable_iff_nat

private theorem blockCharge_eq (ν : Measure X) (S : Set X) (K : X → ℝ)
    (ρ : Measure Y) (T : Set Y) (L : Y → ℝ) (r a b : ℝ) (w : Pay) (k : ℕ) :
    blockCharge ν S K ρ T L r a b w k =
      ∑ n ∈ block r k, w n * (laplaceIntegral ν S K (a * exp k) /
        laplaceIntegral ρ T L (b * exp k)) := by
  rw [← Finset.sum_mul, blockCharge]
  ring

/-- Additional arbitrary nonnegative block multipliers. The numerator
temperatures in the two implications differ only by a factor of e.
In particular, this comparison can be applied *after* sampling. -/
theorem block_comparison (h : Data ν S K) (v : Volume ρ T L l m)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hw : Exposure r w x y) (hp : ∀ n, 0 ≤ w n)
    {g z : Pay} (hz : ∀ k, 0 ≤ z k) (hg : ∀ k, ∀ n ∈ block r k, g n = z k)
    (hn : ∀ n, 0 ≤ g n) :
    let Q := Summable (fun n => w n * (g n * ratio ν S K ρ T L r a b n))
    let test := fun c => Summable (fun k => z k * (weight (l+x) (m-1+y) k *
      laplaceIntegral ν S K (c * exp k)))
    (Q → test (a * exp 1)) ∧ (test a → Q) := by
  have hu (n) := mul_nonneg (hp n) (mul_nonneg (hn n) (ratio_nonneg ν S K ρ T L r a b n))
  dsimp only
  rw [summable_blocks hr hu]
  constructor
  · intro hs
    refine (blockCharge_iff v hw ν S K _ hb z).mp ?_
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hz k) ?_) (fun k => ?_) hs
    · rw [blockCharge_eq]
      exact Finset.sum_nonneg fun n _ =>
        mul_nonneg (hp n) (div_nonneg (laplace_ge ..) (laplace_ge ..))
    rw [blockCharge_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [hg k n hn, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hz _)) (hp _)
    obtain ⟨hl, hw⟩ := block_range hr hn
    rw [mul_assoc a]
    exact div_le_div₀ (laplace_ge ..)
      (decreasing h.region h.finite h.measurable h.nonneg (by positivity)
        (mul_le_mul_of_nonneg_left hw ha.le)) (v.positive (by positivity))
      (decreasing v.region v.finite v.measurable v.nonneg (by positivity)
        (mul_le_mul_of_nonneg_left hl hb.le))
  intro hs
  refine Summable.of_nonneg_of_le
    (fun _ => Finset.sum_nonneg fun _ _ => hu _) (fun k => ?_)
    ((blockCharge_iff v hw ν S K _ (mul_pos hb (exp_pos 1)) z).mpr hs)
  rw [blockCharge_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [hg k n hn, mul_left_comm (z k)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hz _)) (hp _)
  obtain ⟨hl, hw⟩ := block_range hr hn
  rw [mul_assoc b]
  exact div_le_div₀ (laplace_ge ..)
    (decreasing h.region h.finite h.measurable h.nonneg (by positivity)
      (mul_le_mul_of_nonneg_left hl ha.le)) (v.positive (by positivity))
    (decreasing v.region v.finite v.measurable v.nonneg (by positivity)
      (mul_le_mul_of_nonneg_left hw hb.le))

/-- Exact test for arbitrary nonnegative weights of known block
exposure. Neither temperature multiplier affects summability. -/
theorem weighted_ratio_iff (h : Data ν S K) (v : Volume ρ T L l m)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hw : Exposure r w x y) (hp : ∀ n, 0 ≤ w n) :
    Summable (fun n => w n * ratio ν S K ρ T L r a b n) ↔ Bounded ν S K (l + x) (m - 1 + y) := by
  have he := block_comparison h v hr ha hb hw hp (z := fun _ => 1) (g := fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => rfl) (fun _ => zero_le_one)
  simp only [one_mul] at he
  exact ⟨fun hs => (h.soft_iff (mul_pos ha (exp_pos 1)) _ _).mp (he.1 hs),
    fun hs => he.2 ((h.soft_iff ha _ _).mpr hs)⟩

/-- Exact calendar test with **one** volume law. The other
experiment may have arbitrary irregular sublevel masses. -/
theorem summable_ratio_iff (h : Data ν S K) (v : Volume ρ T L l m)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    Summable (ratio ν S K ρ T L r a b) ↔ Bounded ν S K (l + r⁻¹) (m - 1) := by
  simpa only [one_mul, add_zero] using weighted_ratio_iff h v hr ha hb (daily hr)
    (fun _ => zero_le_one)

/-- A necessary and sufficient condition for any nonnegative
integrable cost tilt, including the critical log-order boundary. -/
theorem summable_curve_iff (v : Volume μ S K l m) (c : Cost μ S g) (hr : 0 < r) :
    Summable (curve μ S g K r) ↔ Bounded (weightedPrior μ g) S K (l + r⁻¹) (m - 1) := by
  have h : Data (weightedPrior μ g) S K :=
    ⟨v.region, c.finite, v.measurable, v.nonneg⟩
  have he : curve μ S g K r = ratio (weightedPrior μ g) S K μ S K r 1 1 := by
    funext n
    rw [curve, gibbsCost_eq_ratio v.region c.measurable c.nonneg, ratio, one_mul]
  rw [he]
  exact summable_ratio_iff h v hr one_pos one_pos

theorem curve_market (v : Volume μ S K l m) (c : Cost μ S g) (hr : 0 < r) :
    Boundary (curve μ S g K r) (¬Bounded (weightedPrior μ g) S K (l + r⁻¹) (m - 1)) :=
  (boundary_iff (v.curve_ge c r)).mpr (not_congr (summable_curve_iff v c hr))

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

theorem Region.cost (R : Region μ S K) (f : C(X, ℝ)) : Cost μ S (Region.square f) :=
  ⟨Region.square_measurable f, fun x _ => sq_nonneg (f x), R.finite_square f⟩

/-- Which continuous observables can be priced by squared error
without opening a trading opportunity in the disclosure market? -/
theorem Region.inductor_iff (R : Region μ S K) (v : Volume μ S K l m) (hr : 0 < r)
    (f : C(X, ℝ)) :
    LogicalInduction.IsLogicalInductorStream worlds reward desks
      (quotes (curve μ S (Region.square f) K r)) ↔ f ∈ R.ideal (l + r⁻¹) (m - 1) :=
  (criterion_iff (v.curve_ge (R.cost f) r)).trans
    ((summable_curve_iff v (R.cost f) hr).trans (R.mem_iff f).symm)

end Rati.SLT.Sublevel
