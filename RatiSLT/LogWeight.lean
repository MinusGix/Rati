/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SublevelClosure
import RatiSLT.InductionSeries
import Mathlib.Topology.TietzeExtension

/-!
# Continuous observables at the logarithmic budget boundary

A nondecreasing cost that loses at most a fixed factor when a small
loss is squared has a two-sided sublevel law given by direct
multiplication. In particular inverse powers of the logarithm and
of its logarithm give exact power-series tests at the endpoint.

For any positive learning coefficient and **every** logarithmic
credit up to and including multiplicity, the continuous ideal at
this coefficient is neither closed nor radical. A single explicit
profile has a divergent bill while its square is affordable.
The argument uses no analytic or parametric model assumptions.
-/

noncomputable section
namespace Rati.SLT.LogWeight

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal
open Asymptotics

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
  {K G : X → ℝ} {l m p q : ℝ}

/-- A cost stable up to constants under squaring a small input. -/
structure Slow (f : ℝ → ℝ) : Prop where
  positive : ∀ x > 0, 0 < f x
  mono : MonotoneOn f (Ici 0)
  square : ∃ a > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), a * f x ≤ f (x ^ 2)

/-- Every positive power tends to zero at least as fast. A
geometric grid suffices since going from one grid point to the next
is a smaller change than squaring the input. -/
theorem Slow.lower {f : ℝ → ℝ} (hf : Slow f) {r : ℝ} (hr : 0 < r) :
    ∃ b > (0 : ℝ), ∀ x ∈ Ioc (0 : ℝ) 1, b * x ^ r ≤ f x := by
  obtain ⟨a,ha,hs⟩ := hf.square
  obtain ⟨ρ,hρ,hh⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp hs
  have he : Tendsto (fun x : ℝ => x ^ r) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using
      ((continuousAt_id (x := (0 : ℝ))).rpow_const (p := r) (.inr hr.le)).continuousWithinAt
        (s := Ioi 0) |>.tendsto
  obtain ⟨δ,hδ,hd,hd'⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT one_pos).and ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 ρ from
    Ioc_mem_nhdsGT hρ).and (he.eventually (gt_mem_nhds ha)))).exists
  have hδ' := hδ.1
  have h (n : ℕ) : f δ * a ^ n ≤ f (δ ^ (n+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hle := pow_le_of_le_one hδ'.le hδ.2.le (Nat.succ_ne_zero n)
      have hsq : (δ ^ (n+1)) ^ 2 ≤ δ ^ (n+1+1) := by
        rw [sq,pow_succ _ (n+1)]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      rw [pow_succ,mul_comm (a ^ n),mul_left_comm]
      exact (mul_le_mul_of_nonneg_left ih ha.le).trans
        ((hh ⟨pow_pos hδ' _,hle.trans hd.2⟩).trans
          (hf.mono (sq_nonneg (δ ^ (n+1))) (pow_nonneg hδ'.le (n+1+1)) hsq))
  refine ⟨f δ,hf.positive _ hδ',fun x hx => ?_⟩
  obtain ⟨n,hn,hx'⟩ := exists_nat_pow_near_of_lt_one hx.1 hx.2 hδ' hδ.2
  refine le_trans ?_ ((h n).trans (hf.mono (pow_nonneg hδ'.le _) hx.1.le hn.le))
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hx.1.le hx' hr.le).trans ?_)
    (hf.positive _ hδ').le
  rw [← rpow_natCast_mul hδ'.le,mul_comm (n : ℝ),rpow_mul_natCast hδ'.le]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hδ'.le _) hd'.le n

/-- An affine majorant at the moving scale x, uniform over any
fixed bounded loss range. -/
theorem Slow.affine {f : ℝ → ℝ} (hf : Slow f) {M : ℝ} (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) M,
      f y ≤ C * f x * (1 + y / x) := by
  obtain ⟨a,ha,hs⟩ := hf.square
  obtain ⟨b,hb,hb'⟩ := hf.lower (by norm_num : (0 : ℝ) < 1/2)
  let C := max a⁻¹ (f M / b)
  have hc : 0 < C := lt_max_of_lt_left (inv_pos.mpr ha)
  have ht : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ h => sqrt_pos.mpr h⟩
    simpa using (continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine ⟨C,hc,?_⟩
  filter_upwards [ht.eventually hs,Ioc_mem_nhdsGT one_pos] with x hx h y hy
  have hx' := hf.positive _ h.1
  rcases le_total y (√x) with h'|h'
  · rw [sq_sqrt h.1.le] at hx
    refine (hf.mono hy.1 (sqrt_nonneg x) h').trans ?_
    refine le_trans ((le_inv_mul_iff₀ ha).mpr hx) ?_
    refine (mul_le_mul_of_nonneg_right (show a⁻¹ ≤ C from le_max_left _ _) hx'.le).trans ?_
    exact le_mul_of_one_le_right (mul_pos hc hx').le
      (le_add_of_nonneg_right (div_nonneg hy.1 h.1.le))
  have hb'' := hb' x h
  rw [← sqrt_eq_rpow] at hb''
  have hm : f M ≤ C * b := (div_le_iff₀ hb).mp (le_max_right _ _)
  refine (hf.mono hy.1 hM.le hy.2).trans (hm.trans ?_)
  have hu : b * x ≤ f x * y := by
    calc
      _ = b * √x * √x := by rw [mul_assoc,Real.mul_self_sqrt h.1.le]
      _ ≤ _ := mul_le_mul hb'' h' (sqrt_nonneg _) hx'.le
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hx'.le)
  rw [← mul_div_assoc]
  exact (le_div_iff₀ h.1).mpr hu

private theorem pointwise {f : ℝ → ℝ} (hf : Slow f) (h₀ : 0 ≤ f 0)
    {a x z D : ℝ} (ha : 0 < a) (hx : 0 < x) (hz : 0 ≤ z) (hd : 0 < D)
    (hs : a * f x ≤ f (x ^ 2)) :
    a * f x * (z - x - z^2 / D) ≤ D * f (x * z) := by
  have h₁ := mul_nonneg hx.le hz
  have hn := mul_nonneg hd.le (h₀.trans (hf.mono (mem_Ici.mpr (le_refl 0)) h₁ h₁))
  have hp := mul_pos ha (hf.positive _ hx)
  rcases le_total z x with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hp.le
      (sub_nonpos.mpr ((sub_nonpos.mpr h).trans (div_nonneg (sq_nonneg z) hd.le)))).trans hn
  rcases le_total z D with h'|h'
  · have he := hs.trans (hf.mono (sq_nonneg x) h₁
      ((sq x).trans_le (mul_le_mul_of_nonneg_left h hx.le)))
    rw [mul_comm D]
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (div_nonneg (sq_nonneg z) hd.le)).trans
      ((sub_le_self z hx.le).trans h')) hp.le).trans (mul_le_mul_of_nonneg_right he hd.le)
  have he : z ≤ z^2 / D := (le_div_iff₀ hd).mpr (by
    rw [sq]; exact mul_le_mul_of_nonneg_left h' hz)
  exact (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)).trans hn

/-- A two-sided expectation estimate needing only a lower and
upper first moment and an upper second moment at the chosen scale.
It is uniform over probability measures and arbitrary random variables.
Here z denotes the variable divided by its scale x. -/
theorem Slow.mean {f : ℝ → ℝ} (hf : Slow f) (h₀ : 0 ≤ f 0)
    {M d u : ℝ} (hM : 0 < M) (hd : 0 < d) (hu : 0 < u) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ∀ (ν : Measure X) [IsProbabilityMeasure ν] (z : X → ℝ),
      (∀ᵐ w ∂ν, 0 ≤ z w ∧ x * z w ≤ M) →
      Integrable z ν → Integrable (fun w => z w ^ 2) ν →
      Integrable (fun w => f (x * z w)) ν →
      d ≤ ∫ w, z w ∂ν → (∫ w, z w ∂ν) ≤ u → (∫ w, z w ^ 2 ∂ν) ≤ u →
      c * f x ≤ (∫ w, f (x * z w) ∂ν) ∧ (∫ w, f (x * z w) ∂ν) ≤ C * f x := by
  obtain ⟨a,ha,hs⟩ := hf.square
  obtain ⟨b,hb,haff⟩ := hf.affine hM
  let D := (4 * u) / d
  have hD : 0 < D := by unfold D; positivity
  refine ⟨a * (d/2) / D, by positivity,b * (1+u),by positivity,?_⟩
  filter_upwards [hs,haff,Ioo_mem_nhdsGT (show 0 < d/4 by positivity)]
    with x hx h hxd ν _ z hz hi hi' hf' hlow hhigh hsq
  have hx' := hf.positive x hxd.1
  constructor
  · have he := integral_mono_ae
      (((hi.sub (integrable_const x)).sub (hi'.div_const D)).const_mul (a * f x))
      (hf'.const_mul D)
      (hz.mono fun _ h => pointwise hf h₀ ha hxd.1 h.1 hD hx)
    simp only [Pi.sub_apply] at he
    rw [integral_const_mul,integral_const_mul,
      integral_sub (show Integrable (fun w => z w - x) ν from hi.sub (integrable_const x))
        (hi'.div_const D),
      integral_sub hi (integrable_const x),integral_div,integral_const,probReal_univ,
      one_smul] at he
    have hq : (∫ w, z w ^ 2 ∂ν) / D ≤ d/4 := by
      refine (div_le_iff₀ hD).mpr (hsq.trans_eq ?_)
      unfold D
      field_simp
    rw [div_mul_eq_mul_div,div_le_iff₀' hD]
    refine le_trans ?_ he
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hxd.2]) (mul_pos ha hx').le
  have he := integral_mono_ae hf' (((integrable_const 1).add hi).const_mul (b * f x))
    (hz.mono fun w hw => by
      have h' := h (x * z w) ⟨mul_nonneg hxd.1.le hw.1,hw.2⟩
      rwa [mul_div_cancel_left₀ _ hxd.1.ne'] at h')
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add (integrable_const 1) hi,integral_const,
    probReal_univ,one_smul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hhigh 1)
    (mul_pos hb hx').le).trans_eq (mul_right_comm _ _ _))

/-- The local cost factors out, up to constants, on the shell
which carries at least half the mass. -/
theorem Slow.transfer {f : ℝ → ℝ} (hf : Slow f) (hv : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ∞) (hK : Measurable K)
    (hn : ∀ x ∈ S, 0 ≤ K x) :
    sublevelVol (weightedPrior μ (f ∘ K)) S K =Θ[𝓝[>] (0 : ℝ)]
      (fun ε => f ε * llcScale l m ε) := by
  obtain ⟨a,ha,hs⟩ := hf.square
  obtain ⟨c,hc,h⟩ := sublevel_outer_shell hv hl
  let V := sublevelVol μ S K
  let U := sublevelVol (weightedPrior μ (f ∘ K)) S K
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hh : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      a / 2 * (f ε * V ε) ≤ U ε ∧ U ε ≤ f ε * V ε := by
    filter_upwards [hs,h,Ioo_mem_nhdsGT (inv_pos.mpr hc')] with ε he hε hε'
    obtain ⟨h₁,h₂⟩ := shell_bounds hS hμ hK hn (fun _ hy => (hf.positive _ hy).le)
      hf.mono hc hε'.1
    have h' : a * f ε ≤ f (ε / c) := by
      refine he.trans (hf.mono (sq_nonneg ε) (div_pos hε'.1 hc').le ?_)
      rw [sq,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hε'.2.le hε'.1.le
    have hu : V ε / 2 ≤ V ε - V (ε / c) := by unfold V; linarith
    refine ⟨?_,h₂⟩
    have hv' := div_nonneg (sublevelVol_nonneg μ S K ε) (by norm_num : (0 : ℝ) ≤ 2)
    refine le_trans ?_ ((mul_le_mul h' hu hv' (hf.positive _ (div_pos hε'.1 hc')).le).trans h₁)
    unfold V
    exact le_of_eq (by ring)
  refine IsTheta.trans (g := fun ε => f ε * V ε) ?_
    ((isTheta_refl f _).mul hv)
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [hh] with ε he
    rw [one_mul,Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _)]
    exact he.2.trans (le_abs_self _)
  refine IsBigO.of_bound (a / 2)⁻¹ ?_
  filter_upwards [hh,eventually_mem_nhdsWithin] with ε he hε
  rw [Real.norm_of_nonneg (mul_nonneg (hf.positive _ hε).le (sublevelVol_nonneg _ _ _ _)),
    Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _),le_inv_mul_iff₀ (half_pos ha)]
  exact he.1

/-- Clipping at unit scale only regularizes the cost away from
zero. Both logarithms are ordinary real logarithms. -/
def clock (x : ℝ) := max 1 (-log x)

def decay (p q : ℝ) (x : ℝ) :=
  if x = 0 then 0 else clock x ^ (-p) * max 1 (log (clock x)) ^ (-q)

theorem one_clock (x : ℝ) : 1 ≤ clock x := le_max_left _ _
theorem clock_pos (x : ℝ) : 0 < clock x := zero_lt_one.trans_le (one_clock x)

@[simp] theorem at_zero (p q : ℝ) : decay p q 0 = 0 := ite_eq_left rfl

theorem log_pos' (x : ℝ) : 0 < max 1 (log (clock x)) := lt_max_of_lt_left one_pos

theorem decay_pos (p q : ℝ) {x} (hx : 0 < x) : 0 < decay p q x := by
  rw [decay,ite_eq_right hx.ne']
  exact mul_pos (rpow_pos_of_pos (clock_pos _) _) (rpow_pos_of_pos (log_pos' _) _)

theorem decay_nonneg (p q x : ℝ) : 0 ≤ decay p q x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [decay,ite_eq_right hx]
  exact mul_nonneg (rpow_nonneg (clock_pos _).le _) (rpow_nonneg (log_pos' _).le _)

theorem decay_le (hp : 0 ≤ p) (hq : 0 ≤ q) (x : ℝ) : decay p q x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [decay,ite_eq_right hx]
  refine le_trans (mul_le_of_le_one_left (rpow_nonneg (log_pos' _).le _)
    (rpow_le_one_of_one_le_of_nonpos (one_clock _) (neg_nonpos.mpr hp))) ?_
  exact rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (neg_nonpos.mpr hq)

theorem monotone (hp : 0 ≤ p) (hq : 0 ≤ q) : MonotoneOn (decay p q) (Ici 0) := by
  intro x hx y _ hxy
  rcases (show 0 ≤ x from hx).eq_or_lt with h|h
  · rw [← h,at_zero]
    exact decay_nonneg _ _ _
  have hc : clock y ≤ clock x :=
    max_le_max le_rfl (neg_le_neg (log_le_log h hxy))
  rw [decay,ite_eq_right h.ne',decay,ite_eq_right (h.trans_le hxy).ne']
  exact mul_le_mul (rpow_le_rpow_of_nonpos (clock_pos _) hc (neg_nonpos.mpr hp))
    (rpow_le_rpow_of_nonpos (log_pos' _)
      (max_le_max le_rfl (log_le_log (clock_pos _) hc)) (neg_nonpos.mpr hq))
    (rpow_nonneg (log_pos' _).le _) (rpow_nonneg (clock_pos _).le _)

theorem slow (hp : 0 ≤ p) (hq : 0 ≤ q) : Slow (decay p q) where
  positive _ hx := decay_pos _ _ hx
  mono := monotone hp hq
  square := by
    refine ⟨(2 : ℝ) ^ (-p) * (2 : ℝ) ^ (-q),by positivity,?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have h₁ : clock (x^2) ≤ 2 * clock x := by
      apply max_le
      · linarith [one_clock x]
      rw [log_pow,Nat.cast_ofNat]
      linarith [show -log x ≤ clock x from le_max_right _ _]
    have h₂ : max 1 (log (clock (x^2))) ≤ 2 * max 1 (log (clock x)) := by
      have h₂ := log_le_log (clock_pos _) h₁
      rw [log_mul (by norm_num) (clock_pos _).ne'] at h₂
      have h₃ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      apply max_le <;> linarith [le_max_left (1 : ℝ) (log (clock x)),
        le_max_right (1 : ℝ) (log (clock x))]
    have hx' : 0 < x := hx
    rw [decay,ite_eq_right hx'.ne',decay,ite_eq_right (sq_pos_of_ne_zero hx'.ne').ne',
      mul_mul_mul_comm,← mul_rpow (by norm_num) (clock_pos x).le,
      ← mul_rpow (by norm_num) (log_pos' x).le]
    exact mul_le_mul (rpow_le_rpow_of_nonpos (clock_pos _) h₁ (neg_nonpos.mpr hp))
      (rpow_le_rpow_of_nonpos (log_pos' _) h₂ (neg_nonpos.mpr hq))
      (rpow_nonneg (mul_nonneg (by norm_num) (log_pos' x).le) _)
      (rpow_nonneg (clock_pos _).le _)

theorem isContinuous (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p ∨ 0 < q) :
    Continuous (decay p q) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    rw [continuousAt_iff_punctured_nhds,at_zero]
    have ht : Tendsto clock (𝓝[≠] 0) atTop :=
      tendsto_atTop_mono (fun x => le_max_right _ _)
        (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsNE_zero)
    have ht' : Tendsto (fun x => max 1 (log (clock x))) (𝓝[≠] 0) atTop :=
      tendsto_atTop_mono (fun x => le_max_right _ _) (tendsto_log_atTop.comp ht)
    rcases h with h|h
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_rpow_neg_atTop h).comp ht)
        (Eventually.of_forall (decay_nonneg p q)) ?_
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      rw [decay,ite_eq_right (show x ≠ 0 from hx)]
      exact mul_le_of_le_one_right (rpow_nonneg (clock_pos x).le _)
        (rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (neg_nonpos.mpr hq))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop h).comp ht')
      (Eventually.of_forall (decay_nonneg p q)) ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    rw [decay,ite_eq_right (show x ≠ 0 from hx)]
    exact mul_le_of_le_one_left (rpow_nonneg (log_pos' x).le _)
      (rpow_le_one_of_one_le_of_nonpos (one_clock _) (neg_nonpos.mpr hp))
  have h₁ : ContinuousAt clock x := continuousAt_const.max (continuousAt_log hx).neg
  have h₂ := continuousAt_const (y := (1 : ℝ)) |>.max (h₁.log (clock_pos x).ne')
  refine ((h₁.rpow_const (p := -p) (.inl (clock_pos x).ne')).mul
    (h₂.rpow_const (p := -q) (.inl (log_pos' x).ne'))).congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (ite_eq_right hy).symm

theorem squared (p q x : ℝ) :
    decay p q x ^ 2 = decay (2*p) (2*q) x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [decay,ite_eq_right hx,decay,ite_eq_right hx,mul_pow,
    ← Real.rpow_mul_natCast (clock_pos _).le,← Real.rpow_mul_natCast (log_pos' _).le]
  congr 2 <;> push_cast <;> ring

theorem at_radius (p q : ℝ) :
    ∀ᶠ n in atTop, decay p q (Sublevel.radius n) = (n : ℝ) ^ (-p) * log (n : ℝ) ^ (-q) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_ge_atTop 1,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with n hn hn'
  rw [decay,ite_eq_right (Sublevel.radius_pos n).ne',clock,Sublevel.radius,log_exp,
    neg_neg,max_eq_right hn,max_eq_right (show 1 ≤ log (n : ℝ) from hn')]

/-- Exact third-order summability threshold. Equality at the
first two orders is decided by the last power, with divergence at
the final endpoint. Only the values on S matter. -/
theorem boundary (hv : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ∞) (hK : Measurable K)
    (hn : ∀ x ∈ S, 0 ≤ K x) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hG : ∀ w ∈ S, G w = decay p q (K w)) (t : ℝ) :
    Sublevel.Bounded (weightedPrior μ G) S K l t ↔
      m - p < t ∨ m - p = t ∧ 1 < q := by
  have he : sublevelVol (weightedPrior μ G) S K =
      sublevelVol (weightedPrior μ (decay p q ∘ K)) S K := by
    funext ε
    have hm := hS.inter (measurableSet_le hK (measurable_const (a := ε)))
    rw [sublevelVol,sublevelVol,weightedPrior,weightedPrior,withDensity_apply _ hm,
      withDensity_apply _ hm]
    exact congrArg ENNReal.toReal (setLIntegral_congr_fun hm fun w hw => by simp [hG w hw.1])
  have ht := (slow hp hq).transfer hv hl hS hμ hK hn
  have hr : (fun n => Sublevel.weight l t n *
      sublevelVol (weightedPrior μ G) S K (Sublevel.radius n)) =Θ[atTop]
      Disclosure.profile (m - 1 - t - p) (-q) := by
    rw [he]
    refine ((isTheta_refl (Sublevel.weight l t) atTop).mul
      (ht.comp_tendsto Sublevel.radius_limit)).trans_eventuallyEq ?_
    filter_upwards [at_radius p q,eventually_gt_atTop 0] with n hd hn
    have hn' : 0 < (n : ℝ) := by positivity
    simp only [Function.comp_apply,hd,Disclosure.profile,Sublevel.weight,llcScale]
    rw [Sublevel.radius,log_exp,neg_neg,rpow_def_of_pos (exp_pos _),log_exp]
    rw [show -(n : ℝ) * l = -(l * n) by ring,exp_neg,
      show m - 1 - t - p = -t + -p + (m - 1) by ring,rpow_add hn',rpow_add hn']
    field_simp
  rw [Sublevel.bounded_iff,hr.summable_iff_nat,Disclosure.profile_iff]
  constructor
  · rintro (h|⟨h,h'⟩)
    · exact .inl (by linarith)
    exact .inr ⟨by linarith,by linarith⟩
  rintro (h|⟨h,h'⟩)
  · exact .inl (by linarith)
  exact .inr ⟨by linarith,by linarith⟩

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  (R : Sublevel.Region μ S K) {s t : ℝ}

/-- A continuous observable of either sign is tested by its square. -/
theorem mem (hv : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hn : ∀ x ∈ S, 0 ≤ K x) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f : C(X, ℝ)} (hf : ∀ w ∈ S, f w = decay p q (K w)) :
    f ∈ R.ideal l t ↔ m - 2*p < t ∨ m - 2*p = t ∧ 1 < 2*q := by
  rw [R.mem_iff]
  exact boundary hv hl R.compact.measurableSet R.finite R.measurable hn
    (by positivity) (by positivity) (fun w hw => by
      rw [Sublevel.Region.square,hf w hw,squared]) _

variable [NormalSpace X]

include R in
omit [OpensMeasurableSpace X] in
/-- Extend an arbitrary continuous scalar function of the loss
off the compact parameter region. -/
theorem extend (hK : ContinuousOn K S) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ f : C(X, ℝ), ∀ x ∈ S, f x = g (K x) := by
  let a : C(S,ℝ) :=
    ⟨fun x => g (K x),hg.comp (continuousOn_iff_continuous_domRestrict.mp hK)⟩
  obtain ⟨f,h⟩ := ContinuousMap.exists_restrict_eq R.compact.isClosed a
  exact ⟨f,fun x hx => DFunLike.congr_fun h ⟨x,hx⟩⟩

/-- At the exact endpoint choose the squared cost
`(-log K)^{-(m-t)} / log(-log K)` near zero. The bill diverges,
while the bill of the squared observable converges. -/
theorem critical_witness (hv : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hK : ContinuousOn K S) (hn : ∀ x ∈ S, 0 ≤ K x) (ht : t ≤ m) :
    ∃ f : C(X, ℝ), (∀ w ∈ S, f w = decay ((m-t)/2) (1/2) (K w)) ∧
      f ∉ R.ideal l t ∧ f ^ 2 ∈ R.ideal l t := by
  have hp : 0 ≤ (m - t) / 2 := by linarith
  have hq : 0 < (1 : ℝ) / 2 := by norm_num
  obtain ⟨f,hf⟩ := Rati.SLT.LogWeight.extend R hK (isContinuous hp hq.le (.inr hq))
  refine ⟨f,hf,?_,?_⟩
  · rw [mem R hv hl hn hp hq.le hf]
    rintro (h|⟨h,h'⟩) <;> linarith
  have he (w) (hw : w ∈ S) :
      (f ^ 2) w = decay (2 * ((m - t) / 2)) (2 * (1/2)) (K w) := by
    rw [ContinuousMap.pow_apply,hf w hw,squared]
  rw [mem R hv hl hn (by positivity) (by positivity) he]
  rcases ht.lt_or_eq with h|h
  · exact .inl (by linarith)
  exact .inr ⟨by linarith,by norm_num⟩

include R in
omit [NormalSpace X] in
private theorem same_mass {F H : X → ℝ} (h : ∀ x ∈ S, F x = H x) (ε : ℝ) :
    sublevelVol (weightedPrior μ F) S K ε = sublevelVol (weightedPrior μ H) S K ε := by
  have hm := R.compact.measurableSet.inter
    (measurableSet_le R.measurable (measurable_const (a := ε)))
  rw [sublevelVol,sublevelVol,weightedPrior,weightedPrior,withDensity_apply _ hm,
    withDensity_apply _ hm]
  exact congrArg ENNReal.toReal (setLIntegral_congr_fun hm fun w hw => by simp [h w hw.1])

omit [NormalSpace X] in
theorem power_mem (hv : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hn : ∀ x ∈ S, 0 ≤ K x) (hp : 0 ≤ p)
    {f : C(X, ℝ)} (hf : ∀ x ∈ S, f x = K x ^ p) :
    f ∈ R.ideal s t ↔ s < l + 2*p ∨ s = l + 2*p ∧ m < t := by
  have he (x) (hx : x ∈ S) : Sublevel.Region.square f x = K x ^ (2*p) := by
    rw [Sublevel.Region.square,hf x hx,← rpow_mul_natCast (hn x hx)]
    ring_nf
  rw [R.mem_iff,Sublevel.Bounded]
  simp_rw [Sublevel.bill,same_mass R he]
  exact Sublevel.threshold (weightedPrior_loss_power hv hl R.compact.measurableSet R.finite
    R.measurable hn (by positivity : 0 ≤ 2*p))

/-- Each proper ideal is strictly contained in its radical. -/
theorem radical_gap (hv : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hK : ContinuousOn K S) (hn : ∀ x ∈ S, 0 ≤ K x) (h : R.ideal s t ≠ ⊤) :
    R.ideal s t < (R.ideal s t).radical := by
  refine lt_of_le_not_ge Ideal.le_radical fun h' => ?_
  rw [Ne,R.top_threshold hv] at h
  rcases lt_trichotomy s l with hs|rfl|hs
  · exact h (.inl hs)
  · obtain ⟨f,_,hf,hg⟩ := critical_witness R hv hl hK hn
      (show t ≤ m from le_of_not_gt fun h' => h (.inr ⟨rfl,h'⟩))
    exact hf (h' ⟨2,hg⟩)
  let p := 3 * (s - l) / 8
  have hp : 0 < p := by unfold p; linarith
  obtain ⟨f,hf⟩ := Rati.SLT.LogWeight.extend R hK
    (continuous_id.rpow_const (p := p) fun _ => .inr hp.le)
  have he (x) (hx : x ∈ S) : (f ^ 2) x = K x ^ (2*p) := by
    rw [ContinuousMap.pow_apply,hf x hx,id_eq,← rpow_mul_natCast (hn x hx)]
    ring_nf
  have h₂ : f ^ 2 ∈ R.ideal s t :=
    (power_mem R hv hl hn (by positivity) he).mpr (.inl (by unfold p; linarith))
  have h₁ := (power_mem R hv hl hn hp.le hf).mp (h' ⟨2,h₂⟩)
  unfold p at h₁
  rcases h₁ with h'|⟨h',_⟩ <;> linarith

/-- At small y every finite power of a single inverse logarithm
dominates y. The exponent zero is harmless at y = 0. -/
private theorem dominates (k : ℕ) :
    ∃ δ > (0 : ℝ), ∀ y ∈ Icc 0 δ, y ≤ decay 1 0 y ^ k := by
  have ht := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ)
    (by norm_num : (-1 : ℝ) < 0)).bound one_pos
  have h : ∀ᶠ y : ℝ in 𝓝[>] 0, y ≤ decay 1 0 y ^ k := by
    filter_upwards [ht,tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),
      eventually_mem_nhdsWithin] with y hy hl hp
    have hy' : 0 < y := hp
    have he : clock y = -log y := max_eq_right (by linarith)
    have hu : (-log y) ^ k ≤ y⁻¹ := by
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _),one_mul,rpow_natCast,
        abs_of_nonpos (by linarith : log y ≤ 0),rpow_neg_one,Real.norm_of_nonneg
          (inv_nonneg.mpr hy'.le)] at hy
      exact hy
    rw [decay,ite_eq_right hy'.ne',neg_zero,rpow_zero,mul_one,he,rpow_neg_one,inv_pow]
    exact (le_inv_comm₀ hy' (pow_pos (by linarith) _)).mpr hu
  obtain ⟨δ,hδ,hh⟩ := (nhdsGT_basis_of_exists_gt (exists_gt (0 : ℝ))).mem_iff.mp h
  refine ⟨δ/2,half_pos hδ,fun y hy => ?_⟩
  rcases hy.1.eq_or_lt with h|h
  · subst y
    exact pow_nonneg (decay_nonneg _ _ _) _
  exact hh ⟨h,hy.2.trans_lt (half_lt_self hδ)⟩

omit [NormalSpace X] in
theorem compare_near {f g : C(X, ℝ)}
    (h : ∀ᶠ n in atTop, ∀ x ∈ S, K x ≤ Sublevel.radius n → g x ^ 2 ≤ f x ^ 2)
    (hf : f ∈ R.ideal s t) : g ∈ R.ideal s t := by
  rw [R.mem_iff,Sublevel.bounded_iff] at hf ⊢
  refine Summable.of_norm_bounded_eventually hf ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (Sublevel.weight_nonneg _ _ _) (sublevelVol_nonneg _ _ _ _)),
    R.mass,R.mass]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (R.integral_square g inter_subset_left)
    (R.integral_square f inter_subset_left)
    (R.compact.measurableSet.inter (measurableSet_le R.measurable measurable_const))
    (fun x hx => hn x hx.1 hx.2)) (Sublevel.weight_nonneg _ _ _)

/-- A single continuous function in the closure of *every* budget
ideal, whose every finite power misses every proper ideal. -/
theorem universal_witness (hv : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hK : ContinuousOn K S) (hn : ∀ x ∈ S, 0 ≤ K x) :
    ∃ f : C(X, ℝ), ∀ s t : ℝ, f ∈ closure (R.ideal s t : Set C(X, ℝ)) ∧
      (R.ideal s t ≠ ⊤ → ∀ k : ℕ, f ^ k ∉ R.ideal s t) := by
  obtain ⟨g,hg,hg',_⟩ := critical_witness R hv hl hK hn (le_refl m)
  let f : C(X,ℝ) := ⟨fun x => decay 1 0 (g x),
    (isContinuous zero_le_one le_rfl (.inl one_pos)).comp g.continuous⟩
  refine ⟨f,fun s t => ⟨(R.closure_iff f).mpr ?_,?_⟩⟩
  · intro x hx
    change decay 1 0 (g x) = 0
    rw [hg _ (R.forbidden_subset s t hx),R.forbidden_zero hK hn hx,at_zero,at_zero]
  intro h k hf
  have hle : R.ideal s t ≤ R.ideal l m := by
    apply R.filtration
    rw [Ne,R.top_threshold hv] at h
    rcases lt_trichotomy l s with he|he|he
    · exact .inl he
    · exact .inr ⟨he,le_of_not_gt fun hm => h (.inr ⟨he.symm,hm⟩)⟩
    exact (h (.inl he)).elim
  refine hg' (compare_near R ?_ (hle hf))
  obtain ⟨δ,hδ,hd⟩ := dominates k
  have hg₀ := (isContinuous (by linarith : 0 ≤ (m-m)/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (.inr (by norm_num))).tendsto 0
  rw [at_zero] at hg₀
  have hh := (hg₀.comp (tendsto_nhdsWithin_iff.mp Sublevel.radius_limit).1).eventually
    (gt_mem_nhds hδ)
  filter_upwards [hh] with n hh x hx he
  have hgx : g x ∈ Icc 0 δ := by
    rw [hg x hx]
    exact ⟨decay_nonneg _ _ _,(monotone (by linarith : 0 ≤ (m-m)/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (hn x hx) (Sublevel.radius_pos n).le he).trans
        (le_of_lt hh)⟩
  rw [ContinuousMap.pow_apply]
  exact pow_le_pow_left₀ hgx.1 (hd (g x) hgx) 2

/-- Exact separation of the ideal, its radical, and its closure.
The closure here is the compact-open closure. -/
theorem strict_chain [LocallyCompactSpace X] (hv : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hK : ContinuousOn K S) (hn : ∀ x ∈ S, 0 ≤ K x) (h : R.ideal s t ≠ ⊤) :
    R.ideal s t < (R.ideal s t).radical ∧ (R.ideal s t).radical < (R.ideal s t).closure := by
  refine ⟨radical_gap R hv hl hK hn h,lt_of_le_not_ge ?_ ?_⟩
  · rintro f ⟨k,hf⟩
    rw [R.ideal_closure]
    intro x hx
    have hz := R.zero_on hf x hx
    rw [ContinuousMap.pow_apply] at hz
    exact eq_zero_of_pow_eq_zero hz
  obtain ⟨f,hf⟩ := universal_witness R hv hl hK hn
  intro he
  obtain ⟨k,hk⟩ := he (show f ∈ (R.ideal s t).closure from (hf s t).1)
  exact (hf s t).2 h k hk

end Rati.SLT.LogWeight
