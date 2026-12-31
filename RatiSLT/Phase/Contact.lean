/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Diagram
import RatiSLT.Phase.Margins
import Mathlib.Analysis.Analytic.Order

/-!
# Splitting of finite-order contacts

A population level is attained to order k. In each direction the
normalized profile starts like u^k. Perturb the value and the derivative
by Oₚ(σ), where σ tends to zero. If the rescaled center value stays
away from zero in probability, then with high probability the whole
side contains either one transverse switch or no switch. Its direction
is exact, and its distance to the power k is the positive part of the
center deficit up to oₚ(σ).

The only smoothness required of the perturbed curve is differentiability.
Uniform errors of order σ in the values alone would allow spurious
oscillations near the roots.
-/

noncomputable section
namespace Rati.SLT.Phase.Contact

open Filter Topology MeasureTheory Real Set

variable {F f g : ℝ → ℝ} {k : ℕ} {a s t δ D : ℝ}

/-- Population contact with leading signed coefficient a. -/
structure Order (F : ℝ → ℝ) (t : ℝ) (k : ℕ) (a : ℝ) : Prop where
  pos : 0 < k
  lead : a ≠ 0
  factor : ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = a ∧
    ∀ᶠ u in 𝓝 (0:ℝ), F (t+u) - F t = u^k * g u

namespace Order

/-- Read the order and leading coefficient from the derivatives. -/
theorem of_jet (hf : AnalyticAt ℝ F t) (hk : 0 < k)
    (hz : ∀ j, 0 < j → j < k → iteratedDeriv j F t = 0)
    (ha : iteratedDeriv k F t ≠ 0) :
    Order F t k (iteratedDeriv k F t / k.factorial) := by
  have ht : AnalyticAt ℝ (fun u => F (t+u)) 0 :=
    (show AnalyticAt ℝ F (t+0) from by simpa using hf).comp
      (analyticAt_const.add analyticAt_id)
  obtain ⟨g, hg, he⟩ := ht.exists_eventuallyEq_sum_add_pow_mul (k+1)
  refine ⟨hk, div_ne_zero ha (by positivity), fun u =>
    iteratedDeriv k F t / k.factorial + u * g u,
    analyticAt_const.add (analyticAt_id.mul hg), by simp, ?_⟩
  filter_upwards [he] with u hu
  simp only [iteratedDeriv_comp_const_add, add_zero, smul_eq_mul, Finset.sum_range_succ] at hu
  have hh : (∑ j ∈ Finset.range k, u^j / (j.factorial:ℝ) * iteratedDeriv j F t) = F t := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk)]
    · simp
    exact fun j hj hn => by rw [hz j (Nat.pos_of_ne_zero hn) (Finset.mem_range.mp hj), mul_zero]
  rw [hu, hh, pow_succ]
  ring

theorem second (hf : AnalyticAt ℝ F t) (h₁ : deriv F t = 0)
    (h₂ : deriv (deriv F) t ≠ 0) : Order F t 2 (deriv (deriv F) t / 2) := by
  have hd : iteratedDeriv 2 F t ≠ 0 := by
    rwa [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have he := of_jet hf (by decide : 0 < 2) (by
    intro j hj h
    rw [show j = 1 by omega, iteratedDeriv_one, h₁]) hd
  have hu : iteratedDeriv 2 F t = deriv (deriv F) t := by
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simpa only [hu, Nat.factorial_two, Nat.cast_ofNat] using he

/-- Every isolated analytic tie has such an order. -/
theorem exists_of_analytic (hf : AnalyticAt ℝ F t)
    (hn : ¬ F =ᶠ[𝓝 t] fun _ => F t) : ∃ k a, Order F t k a := by
  have hg : AnalyticAt ℝ (fun x => F x - F t) t := hf.sub analyticAt_const
  obtain ⟨k, g, hg, ha, he⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr (by
    intro h
    exact hn (h.mono fun x hx => sub_eq_zero.mp hx))
  have hk : 0 < k := by
    by_contra! h
    exact ha (by simpa [Nat.eq_zero_of_le_zero h] using he.self_of_nhds.symm)
  have ht : Tendsto (fun u => t+u) (𝓝 (0:ℝ)) (𝓝 t) := by
    simpa only [id_eq, add_zero] using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_add t
  refine ⟨k, g t, hk, ha, fun u => g (t+u), ?_, by simp, ?_⟩
  · exact (show AnalyticAt ℝ g (t+0) from by simpa using hg).comp
      (analyticAt_const.add analyticAt_id)
  filter_upwards [ht.eventually he] with u hu
  simpa only [add_sub_cancel_left, smul_eq_mul] using hu

/-- At a tie the energy difference has the same order as the
difference of negative evidences. The leading coefficient scales
by the reciprocal common evidence. -/
theorem energy (hf : AnalyticAt ℝ f t) (hg : AnalyticAt ℝ g t)
    (he : f t = g t) (ho : Order (fun u => exp (-g u) - exp (-f u)) t k a) :
    Order (f-g) t k (a / exp (-g t)) := by
  have hx : Order exp 0 1 1 := by
    simpa using of_jet (t := 0) analyticAt_rexp (by decide : 0 < 1)
      (by intro i hi hi'; omega) (by simp)
  obtain ⟨r, hr, hr₀, hr'⟩ := hx.factor
  obtain ⟨b, hb, hb₀, hb'⟩ := ho.factor
  have hfg : AnalyticAt ℝ (fun u => (f-g) (t+u)) 0 :=
    (show AnalyticAt ℝ (f-g) (t+0) by simpa using hf.sub hg).comp
      (analyticAt_const.add analyticAt_id)
  have hz : (f-g) (t+0) = 0 := by simp [he]
  let m u := exp (-f (t+u)) * r ((f-g) (t+u))
  have hm : AnalyticAt ℝ m 0 := by
    have hf' : AnalyticAt ℝ (fun u => f (t+u)) 0 :=
      (show AnalyticAt ℝ f (t+0) by simpa using hf).comp (analyticAt_const.add analyticAt_id)
    exact (analyticAt_rexp.fun_comp hf'.fun_neg).fun_mul
      ((show AnalyticAt ℝ r ((f-g) (t+0)) by rwa [hz]).fun_comp (f := fun u => (f-g) (t+u)) hfg)
  have hm₀ : m 0 = exp (-g t) := by simp [m, he, hr₀]
  have hm' : m 0 ≠ 0 := by rw [hm₀]; exact (exp_pos _).ne'
  have ht : Tendsto (fun u => (f-g) (t+u)) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [hz] using hfg.continuousAt.tendsto
  refine ⟨ho.pos, div_ne_zero ho.lead (exp_pos _).ne', _, hb.fun_div hm hm',
    by rw [hm₀, hb₀], ?_⟩
  filter_upwards [ht.eventually hr', hb', hm.continuousAt.eventually_ne hm'] with u hu hbu hmu
  rw [exp_zero, pow_one] at hu
  rw [show (f-g) t = 0 by simp [he], sub_zero, ← mul_div_assoc, eq_div_iff hmu, ← hbu]
  change (f-g) (t+u) * (exp (-f (t+u)) * r ((f-g) (t+u))) = _
  rw [mul_left_comm, ← hu, mul_sub, ← exp_add, mul_one, Pi.sub_apply, he, sub_self, sub_zero,
    zero_add, show -f (t+u)+(f (t+u)-g (t+u)) = -g (t+u) by ring]

end Order

/-- Radial coordinate in the signed direction s with a positive
leading term. Use +1 and -1 for the two halves of a contact. -/
def side (F : ℝ → ℝ) (t r s A : ℝ) (u : ℝ) := (F (t+s*u) - r) / A

/-- Local germ normalized to leading coefficient one. -/
structure Normal (F : ℝ → ℝ) (k : ℕ) : Prop where
  pos : 0 < k
  factor : ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 1 ∧
    ∀ᶠ u in 𝓝 (0:ℝ), F u = u^k * g u

theorem Order.normal (h : Order F t k a) (hs : s ≠ 0) :
    Normal (side F t (F t) s (a*s^k)) k := by
  obtain ⟨g, hg, he, hh⟩ := h.factor
  refine ⟨h.pos, fun u => g (s*u)/a, ?_, by simp [he, h.lead], ?_⟩
  · exact ((show AnalyticAt ℝ g (s*0) by simpa using hg).comp
      (analyticAt_const.mul analyticAt_id)).div_const
  have ht : Tendsto (fun u => s*u) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_mul s
  filter_upwards [ht.eventually hh] with u hu
  rw [side, hu, mul_pow]
  have := h.lead
  field_simp

/-- A deterministic neighborhood in which the population curve
and its derivative have uniform polynomial bounds. -/
structure Bounds (F : ℝ → ℝ) (k : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  order : 0 < k
  lower : ∀ u ∈ Icc 0 δ, u^k/2 ≤ F u
  upper : ∀ u ∈ Icc 0 δ, F u ≤ 2*u^k
  slope : ∀ u ∈ Icc 0 δ, u^(k-1)/2 ≤ deriv F u

theorem Normal.bounds (h : Normal F k) : ∀ᶠ δ in 𝓝[>] (0:ℝ), Bounds F k δ := by
  obtain ⟨g, hg, he, hh⟩ := h.factor
  have hp := h.pos
  have hg' := hg.continuousAt.tendsto
  rw [he] at hg'
  have ht := (hg'.const_mul (k:ℝ)).add (tendsto_id.mul hg.deriv.continuousAt.tendsto)
  simp only [mul_one, zero_mul, add_zero] at ht
  have hs : (1:ℝ)/2 < k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hp
    linarith
  have hv : ∀ᶠ u in 𝓝 (0:ℝ), 0 ≤ u →
      u^k/2 ≤ F u ∧ F u ≤ 2*u^k ∧ u^(k-1)/2 ≤ deriv F u := by
    have hd : deriv F =ᶠ[𝓝 (0:ℝ)] deriv (fun u => u^k * g u) := EventuallyEq.deriv hh
    filter_upwards [hh, hd, hg.eventually_analyticAt, hg'.eventually (Ioo_mem_nhds
      (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2)),
      ht.eventually (lt_mem_nhds hs)] with u hu hd ha hb h' h₀
    rw [hu, hd]
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hb.1.le (pow_nonneg h₀ k)],
      by nlinarith [mul_le_mul_of_nonneg_left hb.2.le (pow_nonneg h₀ k)], ?_⟩
    have hd' := ((hasDerivAt_pow k u).mul ha.differentiableAt.hasDerivAt).deriv
    change _ ≤ deriv ((fun x : ℝ => x ^ k) * g) u
    rw [hd', show u^k = u^(k-1)*u by rw [← pow_succ, Nat.sub_add_cancel hp]]
    change (1:ℝ)/2 < k * g u + u * deriv g u at h'
    nlinarith [mul_le_mul_of_nonneg_left h'.le (pow_nonneg h₀ (k-1))]
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp hv
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  have H (u) (hu : u ∈ Icc 0 δ) := hh (y := u)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans_lt hδ.2) hu.1
  exact ⟨hδ.1, hp, fun u hu => (H u hu).1, fun u hu => (H u hu).2.1,
    fun u hu => (H u hu).2.2⟩

/-! ## Finding a root from countably many readings -/

private def probe (f : ℝ → ℝ) (δ : ℝ) (v : ℚ) :=
  if (v:ℝ) ∈ Ioo 0 δ ∧ f v < 0 then (v:ℝ) else 0

/-- Outer edge of the negative readings in a half-window, with
zero as the value when there is no negative reading. -/
def radius (f : ℝ → ℝ) (δ : ℝ) := ⨆ v : ℚ, probe f δ v

theorem measurable_radius {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (h : ∀ u, AEMeasurable (fun ω => G ω u) P) (δ : ℝ) :
    AEMeasurable (fun ω => radius (G ω) δ) P := by
  refine AEMeasurable.iSup (f := fun v ω => probe (G ω) δ v) fun v => ?_
  by_cases hv : (v:ℝ) ∈ Ioo 0 δ
  · let g := (h v).mk _
    have hg : Measurable g := (h v).measurable_mk
    have he : Measurable (fun ω => if g ω < 0 then (v:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt hg measurable_const) measurable_const measurable_const
    refine he.aemeasurable.congr ?_
    filter_upwards [(h v).ae_eq_mk] with ω hw
    simp only [probe, hv, true_and, hw, g]
  simp only [probe, hv, false_and, ite_false]
  exact aemeasurable_const

private theorem radius_eq {r : ℝ} (hr : r ∈ Ioo 0 δ)
    (h : ∀ u ∈ Icc 0 δ, f u < 0 ↔ u < r) : radius f δ = r := by
  have hh (v : ℚ) : probe f δ v ≤ r := by
    unfold probe
    split
    · next hv => exact ((h _ (Ioo_subset_Icc_self hv.1)).mp hv.2).le
    exact hr.1.le
  have he (v : ℚ) : probe f δ v ≤ radius f δ :=
    le_ciSup (show BddAbove (range (probe f δ)) from
      ⟨r, by rintro _ ⟨w, rfl⟩; exact hh w⟩) v
  refine le_antisymm (ciSup_le hh) (le_of_not_gt fun h' => ?_)
  obtain ⟨v, hv, hv'⟩ := exists_rat_btwn (max_lt hr.1 h')
  obtain ⟨hv₀, hv₁⟩ := max_lt_iff.mp hv
  have hi : (v:ℝ) ∈ Ioo 0 δ := ⟨hv₀, hv'.trans hr.2⟩
  have ht := he v
  rw [probe, ite_eq_left ⟨hi, (h _ (Ioo_subset_Icc_self hi)).mpr hv'⟩] at ht
  exact hv₁.not_ge ht

/-- One-sided switch or strict separation on the *entire* window. -/
structure Split (f : ℝ → ℝ) (δ : ℝ) : Prop where
  cases : (radius f δ = 0 ∧ ∀ u ∈ Icc 0 δ, 0 < f u) ∨
    (radius f δ ∈ Ioo 0 δ ∧ f (radius f δ) = 0 ∧ 0 < deriv f (radius f δ) ∧
      ∀ u ∈ Icc 0 δ, (f u < 0 ↔ u < radius f δ) ∧ (0 < f u ↔ radius f δ < u))

namespace Split

theorem absent (h : ∀ u ∈ Icc 0 δ, 0 < f u) : Split f δ := by
  refine ⟨.inl ⟨?_, h⟩⟩
  have he : probe f δ = (fun _ => 0) := by
    ext v
    exact ite_eq_right fun hh => (h _ (Ioo_subset_Icc_self hh.1)).not_gt hh.2
  rw [radius, he, ciSup_const]

theorem present {r : ℝ} (hr : r ∈ Ioo 0 δ) (he : f r = 0) (hd : 0 < deriv f r)
    (hs : ∀ u ∈ Icc 0 δ, (f u < 0 ↔ u < r) ∧ (0 < f u ↔ r < u)) : Split f δ := by
  refine ⟨.inr ?_⟩
  rw [radius_eq hr (fun u hu => (hs u hu).1)]
  exact ⟨hr, he, hd, hs⟩

variable (h : Split f δ)
include h

theorem inside (hδ : 0 < δ) : radius f δ ∈ Icc 0 δ := by
  rcases h.cases with ⟨he, _⟩|⟨he, _⟩
  · rw [he]; exact left_mem_Icc.mpr hδ.le
  exact Ioo_subset_Icc_self he

theorem active (hδ : 0 < δ) : 0 < radius f δ ↔ f 0 < 0 := by
  rcases h.cases with ⟨he, hp⟩|⟨_, _, _, he⟩
  · rw [he]
    exact iff_of_false (lt_irrefl _) (hp _ (left_mem_Icc.mpr hδ.le)).not_gt
  exact (he 0 (left_mem_Icc.mpr hδ.le)).1.symm

theorem roots {u : ℝ} (hu : u ∈ Icc 0 δ) :
    f u = 0 ↔ 0 < radius f δ ∧ u = radius f δ := by
  rcases h.cases with ⟨he, hp⟩|⟨hr, he, _, hs⟩
  · exact iff_of_false (hp _ hu).ne' (fun h' => h'.1.ne he.symm)
  refine ⟨fun h' => ⟨hr.1, ?_⟩, fun h' => h'.2.symm ▸ he⟩
  have h₁ := (hs _ hu).1
  have h₂ := (hs _ hu).2
  rw [h'] at h₁ h₂
  exact le_antisymm (not_lt.mp (mt h₂.mpr (lt_irrefl _))) (not_lt.mp (mt h₁.mpr (lt_irrefl _)))

end Split

/-- Uniform derivative error on one side. -/
structure Close (F f : ℝ → ℝ) (δ D : ℝ) : Prop where
  nonneg : 0 ≤ D
  pop : Differentiable ℝ F
  sample : Differentiable ℝ f
  error : ∀ u ∈ Icc 0 δ, |deriv f u - deriv F u| ≤ D

namespace Bounds

variable (h : Bounds F k δ) (hc : Close F f δ D)
include h

theorem zero : F 0 = 0 := by
  have h₀ := h.lower 0 (left_mem_Icc.mpr h.pos.le)
  have h₁ := h.upper 0 (left_mem_Icc.mpr h.pos.le)
  rw [zero_pow h.order.ne'] at h₀ h₁
  linarith

include hc

theorem value {u : ℝ} (hu : u ∈ Icc 0 δ) : |f u - f 0 - F u| ≤ D*u := by
  rcases hu.1.eq_or_lt with he|hp
  · subst u; simp [h.zero]
  have hd := hc.sample.sub hc.pop
  obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope (f-F) hp hd.continuous.continuousOn
    hd.differentiableOn
  rw [deriv_sub (hc.sample v) (hc.pop v), Pi.sub_apply, Pi.sub_apply, h.zero, sub_zero,
    sub_zero, eq_div_iff hp.ne'] at he
  rw [sub_right_comm, ← he, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (hc.error _ ⟨hv.1.le, hv.2.le.trans hu.2⟩) hp.le

/-- On the inner interval the center sign persists. Outside it the
derivative is strictly positive. -/
theorem split {ρ : ℝ} (hr : ρ ∈ Ioo 0 δ) (hs : ρ ^ k = |f 0| / 4)
    (hd : 16 * D * ρ < |f 0|) (hp : 0 < f δ) : Split f δ := by
  have hi (u) (hu : u ∈ Icc 0 ρ) : |f u - f 0| < |f 0| := by
    have hu' : u ∈ Icc 0 δ := ⟨hu.1, hu.2.trans hr.2.le⟩
    have he := abs_le.mp (h.value hc hu')
    have hh := mul_le_mul_of_nonneg_left hu.2 hc.nonneg
    rw [abs_lt]
    constructor
    · linarith [he.1, h.lower _ hu', pow_nonneg hu.1 k, mul_nonneg hc.nonneg hr.1.le]
    linarith [he.2, h.upper _ hu', pow_le_pow_left₀ hu.1 hu.2 k, mul_nonneg hc.nonneg hr.1.le]
  have hv (u) (hu : u ∈ Icc ρ δ) : 0 < deriv f u := by
    have he : u ∈ Icc 0 δ := ⟨hr.1.le.trans hu.1, hu.2⟩
    have hD : D < ρ^(k-1)/2 := by
      apply lt_of_mul_lt_mul_right _ hr.1.le
      rw [div_mul_eq_mul_div, ← pow_succ, Nat.sub_add_cancel h.order]
      linarith [mul_nonneg hc.nonneg hr.1.le]
    linarith [h.slope _ he, (abs_le.mp (hc.error _ he)).1, pow_le_pow_left₀ hr.1.le hu.1 (k-1)]
  have hm : StrictMonoOn f (Icc ρ δ) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.sample.continuous.continuousOn
      (fun _ hu => hv _ (interior_subset hu))
  rcases lt_or_ge (f 0) 0 with hn|hn
  · have hn' (u) (hu : u ∈ Icc 0 ρ) : f u < 0 := by
      have he := (abs_lt.mp (hi _ hu)).2
      rw [abs_of_neg hn] at he
      linarith
    obtain ⟨r, hr', he⟩ := intermediate_value_Ioo hr.2.le hc.sample.continuous.continuousOn
      (show (0:ℝ) ∈ Ioo (f ρ) (f δ) from ⟨hn' _ (right_mem_Icc.mpr hr.1.le), hp⟩)
    have hu' := Ioo_subset_Icc_self hr'
    refine Split.present ⟨hr.1.trans hr'.1, hr'.2⟩ he (hv _ hu') ?_
    intro u hu
    rcases le_total u ρ with hh|hh
    · have hu₀ := hn' _ ⟨hu.1, hh⟩
      have hr₀ := hh.trans_lt hr'.1
      exact ⟨iff_of_true hu₀ hr₀, iff_of_false hu₀.not_gt hr₀.not_gt⟩
    rw [← he]
    exact ⟨hm.lt_iff_lt ⟨hh, hu.2⟩ hu', hm.lt_iff_lt hu' ⟨hh, hu.2⟩⟩
  have hp' (u) (hu : u ∈ Icc 0 ρ) : 0 < f u := by
    have he := (abs_lt.mp (hi _ hu)).1
    rw [abs_of_nonneg hn] at he
    linarith
  refine Split.absent fun u hu => ?_
  rcases le_total u ρ with hh|hh
  · exact hp' u ⟨hu.1, hh⟩
  exact (hp' ρ (right_mem_Icc.mpr hr.1.le)).trans_le
    (hm.monotoneOn (left_mem_Icc.mpr hr.2.le) ⟨hh, hu.2⟩ hh)

end Bounds

/-- Even at degenerate center noise, the outermost negative reading
gives an endpoint, with a positive residual possible only at zero. -/
theorem endpoint (hδ : 0 < δ) (hf : Continuous f) (he : 0 < f δ) :
    radius f δ ∈ Icc 0 δ ∧ 0 ≤ f (radius f δ) ∧
      (radius f δ = 0 ∨ f (radius f δ) = 0) := by
  have hh (v : ℚ) : probe f δ v ≤ δ := by
    unfold probe
    split
    · next h => exact h.1.2.le
    exact hδ.le
  have hl (v : ℚ) : probe f δ v ≤ radius f δ :=
    le_ciSup (show BddAbove (range (probe f δ)) from
      ⟨δ, by rintro _ ⟨w, rfl⟩; exact hh w⟩) v
  let r := radius f δ
  have h₀ : 0 ≤ r := by simpa [probe, r] using hl 0
  have h₁ : r ≤ δ := ciSup_le hh
  have h₂ : 0 ≤ f r := by
    by_contra! hn
    have hr := h₁.lt_of_ne fun h => he.not_gt (h ▸ hn)
    obtain ⟨a, ha, hs⟩ := Metric.eventually_nhds_iff.mp
      ((hf.tendsto r).eventually (gt_mem_nhds hn))
    obtain ⟨v, hv, hv'⟩ := exists_rat_btwn (lt_min hr (lt_add_of_pos_right _ ha))
    have h : (v:ℝ) ∈ Ioo 0 δ := ⟨h₀.trans_lt hv, hv'.trans_le (min_le_left _ _)⟩
    have hg : f v < 0 := hs (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv)]
      linarith [hv'.trans_le (min_le_right _ _)]) (y := (v:ℝ))
    have ht := hl v
    rw [probe, ite_eq_left ⟨h, hg⟩] at ht
    exact hv.not_ge ht
  refine ⟨⟨h₀, h₁⟩, h₂, or_iff_not_imp_left.mpr fun h => ?_⟩
  have hr := lt_of_le_of_ne h₀ (Ne.symm h)
  refine h₂.antisymm' (le_of_not_gt fun hp => ?_)
  obtain ⟨a, ha, hs⟩ := Metric.eventually_nhds_iff.mp
    ((hf.tendsto r).eventually (lt_mem_nhds hp))
  obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup (f := probe f δ) (max_lt hr (sub_lt_self r ha))
  have hv' : probe f δ v ≤ r := hl v
  obtain ⟨hv₀, hv₁⟩ := max_lt_iff.mp hv
  unfold probe at hv₀ hv₁ hv'
  have hh : (v:ℝ) ∈ Ioo 0 δ ∧ f v < 0 := by
    by_contra hn
    rw [ite_eq_right hn] at hv₀
    exact lt_irrefl _ hv₀
  rw [ite_eq_left hh] at hv₁ hv'
  apply hh.2.not_gt
  refine hs ?_
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv')]
  linarith

theorem Bounds.residual (h : Bounds F k δ) (hc : Close F f δ D) (he : 0 < f δ) :
    |F (radius f δ) - max (-f 0) 0| ≤ D * radius f δ := by
  obtain ⟨hr, hp, hv⟩ := endpoint h.pos hc.sample.continuous he
  have hl := (div_nonneg (pow_nonneg hr.1 k) (by norm_num : (0:ℝ) ≤ 2)).trans (h.lower _ hr)
  obtain ⟨ha, hb⟩ := abs_le.mp (h.value hc hr)
  rcases hv with hz|hz
  · rw [hz] at hp ⊢
    simp [h.zero, hp]
  rw [abs_le]
  rcases le_total (-f 0) 0 with hh|hh
  · rw [max_eq_right hh]
    constructor <;> linarith [mul_nonneg hc.nonneg hr.1]
  rw [max_eq_left hh]
  constructor <;> linarith

/-! ## Random perturbations -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℕ × Ω → ℝ → ℝ} {σ M : ℕ × Ω → ℝ}

/-- Normalized deficit at the point of contact. -/
def deficit (G : ℕ × Ω → ℝ → ℝ) (σ : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  -G x 0 / σ x

/-- Local control in probability, with no independence between
the value and derivative fluctuations. -/
structure Perturbation (P : Measure Ω) [IsProbabilityMeasure P] (F : ℝ → ℝ)
    (G : ℕ × Ω → ℝ → ℝ) (σ : ℕ × Ω → ℝ) (δ : ℝ) : Prop where
  scale : Tendsto σ (inProbability P) (𝓝 0)
  pos : ∀ᶠ x in inProbability P, 0 < σ x
  center : Tight P (deficit G σ)
  slope : ∃ M : ℕ × Ω → ℝ, Tight P M ∧
    ∀ᶠ x in inProbability P, Close F (G x) δ (M x * σ x)

/-- The deficit avoids vanishing intervals with probability tending
to one. This does not require a density at the limiting threshold. -/
def Separated (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ × Ω → ℝ) : Prop :=
  ∀ U : ℕ × Ω → ℝ, Tendsto U (inProbability P) (𝓝 0) → ∀ᶠ x in inProbability P, U x < |Y x|

namespace Perturbation

variable (h : Perturbation P F G σ δ)
include h

theorem small : Tendsto (fun x => |G x 0|) (inProbability P) (𝓝 0) := by
  refine (h.center.abs.mul_vanishing h.scale).congr' ?_
  filter_upwards [h.pos] with x hx
  rw [deficit, abs_div, abs_neg, abs_of_pos hx, div_mul_cancel₀ _ hx.ne']

variable (hb : Bounds F k δ)
include hb

theorem boundary : ∀ᶠ x in inProbability P, 0 < G x δ := by
  obtain ⟨M, hm, hc⟩ := h.slope
  have ht := h.small.add ((hm.mul_vanishing h.scale).mul_const δ)
  have hp := (half_pos (pow_pos hb.pos k)).trans_le (hb.lower _ (right_mem_Icc.mpr hb.pos.le))
  rw [zero_mul, add_zero] at ht
  filter_upwards [hc, ht.eventually (gt_mem_nhds hp)] with x hx he
  linarith [(abs_le.mp (hb.value hx (right_mem_Icc.mpr hb.pos.le))).1, neg_le_abs (G x 0)]

omit h hb in
private theorem root_limit {U : ℕ × Ω → ℝ} (hk : 0 < k)
    (hu : Tendsto U (inProbability P) (𝓝 0)) :
    Tendsto (fun x => U x ^ (k:ℝ)⁻¹) (inProbability P) (𝓝 0) := by
  have hn : 0 < (k:ℝ)⁻¹ := by positivity
  simpa only [zero_rpow hn.ne'] using hu.rpow_const (Or.inr hn.le)

theorem consistent :
    Tendsto (fun x => radius (G x) δ) (inProbability P) (𝓝 0) := by
  obtain ⟨M, hm, hc⟩ := h.slope
  let r x := radius (G x) δ
  have hv : Tendsto (fun x => (r x)^k) (inProbability P) (𝓝 0) := by
    have ht := (h.small.add ((hm.mul_vanishing h.scale).mul_const δ)).const_mul 2
    simp only [zero_mul, add_zero, mul_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [hc, h.boundary hb] with x hx he
      exact pow_nonneg (endpoint hb.pos hx.sample.continuous he).1.1 _
    filter_upwards [hc, h.boundary hb] with x hx he
    have hr := (endpoint hb.pos hx.sample.continuous he).1
    have h₁ := hb.lower _ hr
    have h₂ := (abs_le.mp (hb.residual hx he)).2
    have h₃ := max_le (neg_le_abs (G x 0)) (abs_nonneg _)
    unfold r
    linarith [mul_le_mul_of_nonneg_left hr.2 hx.nonneg]
  refine (root_limit hb.order hv).congr' ?_
  filter_upwards [hc, h.boundary hb] with x hx he
  exact pow_rpow_inv_natCast (endpoint hb.pos hx.sample.continuous he).1.1 hb.order.ne'

theorem split (hs : Separated P (deficit G σ)) :
    ∀ᶠ x in inProbability P, Split (G x) δ := by
  obtain ⟨M, hm, hc⟩ := h.slope
  let ρ x := (|G x 0| / 4) ^ (k:ℝ)⁻¹
  have hr : Tendsto ρ (inProbability P) (𝓝 0) :=
    root_limit hb.order (by simpa only [zero_div] using h.small.div_const 4)
  have hd := hs _ (show Tendsto (fun x => 16 * (M x * ρ x)) (inProbability P) (𝓝 0) by
    simpa only [mul_zero] using (hm.mul_vanishing hr).const_mul 16)
  filter_upwards [hc, h.pos, h.boundary hb, hd, hr.eventually (gt_mem_nhds hb.pos)]
    with x hx hp he hD hu
  rw [deficit, abs_div, abs_neg, abs_of_pos hp, lt_div_iff₀ hp] at hD
  have hh : 16 * (M x * σ x) * ρ x < |G x 0| := by linarith
  have hz : 0 < |G x 0| := lt_of_le_of_lt (by
    have hρ : 0 ≤ ρ x := rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg (by norm_num) hx.nonneg) hρ) hh
  exact hb.split hx ⟨rpow_pos_of_pos (by positivity) _, hu⟩
    (rpow_inv_natCast_pow (by positivity) hb.order.ne') hh he

end Perturbation

/-- The distance to the power k on the noise scale tracks the
positive part of the center deficit. The limit may have an atom at
zero, and the noise and all other fluctuations can be dependent. -/
theorem Normal.distance (h : Normal F k) (hδ : Bounds F k δ)
    (hg : Perturbation P F G σ δ) :
    Tendsto (fun x => radius (G x) δ ^ k / σ x - max (deficit G σ x) 0)
      (inProbability P) (𝓝 0) := by
  obtain ⟨M, hm, hc⟩ := hg.slope
  let r x := radius (G x) δ
  let Y x := max (deficit G σ x) 0
  have hy : Tight P Y := hg.center.abs.dominate <| .of_forall fun x => by
    rw [show Y x = _ from rfl, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hr := hg.consistent hδ
  have hz : Tendsto (fun x => F (r x) / σ x - Y x) (inProbability P) (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) ?_ (hm.mul_vanishing hr))
    filter_upwards [hg.pos, hc, hg.boundary hδ] with x hx hh he
    have hy' : Y x = max (-G x 0) 0 / σ x := by
      rw [← max_div_div_right hx.le, zero_div]; rfl
    rw [sub_zero, norm_eq_abs, hy', ← sub_div, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    rw [show M x * radius (G x) δ * σ x = M x * σ x * r x by unfold r; ring]
    exact hδ.residual hh he
  obtain ⟨g, ha, h₀, he⟩ := h.factor
  have ht : Tendsto (fun x => g (r x)) (inProbability P) (𝓝 1) :=
    h₀ ▸ ha.continuousAt.tendsto.comp hr
  have hs := hz.add (hy.mul_vanishing (show Tendsto
    (fun x => 1 - g (r x)) (inProbability P) (𝓝 0) by
      simpa only [sub_self] using ht.const_sub 1))
  have hw := hs.div ht one_ne_zero
  rw [add_zero, zero_div] at hw
  refine hw.congr' ?_
  filter_upwards [hr.eventually he, ht.eventually_ne one_ne_zero] with x hx hu
  change (F (r x) / σ x - Y x + Y x * (1 - g (r x))) / g (r x) = (r x)^k / σ x - Y x
  rw [hx, div_eq_iff hu]
  ring

/-- A weak limit which puts no mass at zero suffices for a sharp
root count. No density or moment assumption is needed. -/
theorem Separated.of_weak {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z : Ω' → ℝ} {Y : ℕ × Ω → ℝ}
    (ht : TendstoInDistribution (fun n ω => Y (n, ω)) atTop Z (fun _ => P) Q)
    (hz : Q.map Z {0} = 0) : Separated P Y := by
  intro U hu
  refine eventually_inProbability.mpr fun ε hε => ?_
  let A (m : ℕ) := {v : ℝ | |v| ≤ ((m:ℝ)+1)⁻¹}
  have hc (m) : IsClosed (A m) := isClosed_le continuous_abs continuous_const
  have ha : Antitone A := by
    intro i j hij x hx
    apply le_trans (show |x| ≤ ((j:ℝ)+1)⁻¹ from hx)
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) 1)
  have hm := tendsto_measure_iInter_atTop (μ := Q.map Z)
    (fun m => (hc m).measurableSet.nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  have h0 : (Q.map Z) (⋂ m, A m) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hz
    have hn := tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
    exact abs_nonpos_iff.mp (ge_of_tendsto (tendsto_inv_atTop_zero.comp hn)
      (.of_forall fun m => mem_iInter.mp hx m))
  rw [h0] at hm
  obtain ⟨m, hm'⟩ := (hm.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht.tendsto (hc m)
  filter_upwards [eventually_lt_of_limsup_lt (he.trans_lt hm'),
    eventually_inProbability.mp (hu.eventually
      (gt_mem_nhds (by positivity : 0 < ((m:ℝ)+1)⁻¹))) _ (half_pos hε)] with n hn hv
  change P.map (fun ω => Y (n, ω)) (A m) < ENNReal.ofReal (ε/2) at hn
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) (hc m).measurableSet] at hn
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hn.le) hv).trans_eq
      (add_halves ε)))
  exact fun ω h => or_iff_not_imp_right.mpr fun h' => (le_of_not_gt h).trans
    (not_not.mp h').le

/-! ## Pairing the two sides -/

/-- Exact level set in the closed observation window. -/
def window (F : ℝ → ℝ) (t r δ : ℝ) := {u ∈ Icc (t-δ) (t+δ) | F u = r}

variable {r : ℝ}

theorem Split.nonzero (h : Split f δ) (hδ : 0 < δ) : f 0 ≠ 0 := by
  intro he
  obtain ⟨hp, hz⟩ := (h.roots (left_mem_Icc.mpr hδ.le)).mp he
  exact hp.ne hz

theorem Split.simple (h : Split f δ) {u : ℝ} (hu : u ∈ Icc 0 δ) (he : f u = 0) :
    0 < deriv f u := by
  rw [((h.roots hu).mp he).2]
  rcases h.cases with ⟨_, hh⟩|⟨_, _, hd, _⟩
  · exact ((hh u hu).ne' he).elim
  exact hd

/-- Count all the roots in a contact window. An odd contact shifts
to one side. Both sides of an even contact are active or inactive
together. -/
theorem count (ha : a ≠ 0) (hδ : 0 < δ)
    (hp : Split (side F t r 1 a) δ)
    (hn : Split (side F t r (-1) (a * (-1) ^ k)) δ) :
    (window F t r δ).Finite ∧ (window F t r δ).ncard =
      if Even k then if (F t-r)/a < 0 then 2 else 0 else 1 := by
  let u := radius (side F t r 1 a) δ
  let v := radius (side F t r (-1) (a * (-1) ^ k)) δ
  have hu : u ∈ Icc 0 δ := hp.inside hδ
  have hv : v ∈ Icc 0 δ := hn.inside hδ
  have hb : a * (-1) ^ k ≠ 0 := mul_ne_zero ha (pow_ne_zero _ (by norm_num))
  have ep (w) (hw : w ∈ Icc 0 δ) : F (t+w) = r ↔ 0 < u ∧ w = u := by
    simpa only [side, one_mul, div_eq_zero_iff, ha, or_false, sub_eq_zero, u] using hp.roots hw
  have en (w) (hw : w ∈ Icc 0 δ) : F (t-w) = r ↔ 0 < v ∧ w = v := by
    simpa only [side, neg_one_mul, ← sub_eq_add_neg, div_eq_zero_iff, hb, or_false, sub_eq_zero,
      v] using hn.roots hw
  have he (w) : w ∈ window F t r δ ↔ (0 < u ∧ w = t+u) ∨ (0 < v ∧ w = t-v) := by
    constructor
    · rintro ⟨⟨hl, hr⟩, hw⟩
      rcases le_total t w with hh|hh
      · obtain ⟨hu, he⟩ := (ep (w-t) ⟨by linarith, by linarith⟩).mp
          (by rw [add_sub_cancel, hw])
        exact .inl ⟨hu, by linarith⟩
      obtain ⟨hv, he⟩ := (en (t-w) ⟨by linarith, by linarith⟩).mp
        (by rw [sub_sub_cancel, hw])
      exact .inr ⟨hv, by linarith⟩
    rintro (⟨h, rfl⟩|⟨h, rfl⟩)
    · exact ⟨⟨by linarith, by linarith [hu.2]⟩, (ep u hu).mpr ⟨h, rfl⟩⟩
    exact ⟨⟨by linarith [hv.2], by linarith⟩, (en v hv).mpr ⟨h, rfl⟩⟩
  have ph : 0 < u ↔ (F t - r)/a < 0 := by simpa only [side, mul_zero, add_zero] using hp.active hδ
  have nh : 0 < v ↔ (F t - r)/(a * (-1) ^ k) < 0 := by
    simpa only [side, mul_zero, add_zero] using hn.active hδ
  have h₀ : (F t - r)/a ≠ 0 := by simpa only [side, mul_zero, add_zero] using hp.nonzero hδ
  refine ⟨(Set.finite_singleton (t+u) |>.union (Set.finite_singleton (t-v))).subset ?_, ?_⟩
  · intro w hw
    exact (he w).mp hw |>.imp (fun h => h.2) (fun h => h.2)
  split
  · next hk =>
    rw [hk.neg_one_pow, mul_one] at nh
    split
    · next h =>
      apply Set.ncard_eq_two.mpr
      have h₁ := ph.mpr h
      have h₂ := nh.mpr h
      refine ⟨t+u, t-v, by linarith, ?_⟩
      ext w
      simp only [he, h₁, h₂, true_and, mem_insert_iff, mem_singleton_iff]
    · next h =>
      rw [show window F t r δ = ∅ by
        ext w
        simp only [he, ph, nh, h, false_and, or_self, notMem_empty],
        Set.ncard_empty]
  next hk =>
    rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow, mul_neg_one, div_neg, neg_lt_zero] at nh
    apply Set.ncard_eq_one.mpr
    rcases lt_or_gt_of_ne h₀ with h|h
    · exact ⟨t+u, Set.ext fun w => by simp only [he, ph, nh, h, h.not_gt, true_and,
        false_and, or_false, mem_singleton_iff]⟩
    exact ⟨t-v, Set.ext fun w => by simp only [he, ph, nh, h, h.not_gt, true_and,
      false_and, false_or, mem_singleton_iff]⟩

/-- Transfer a probability limit through a high-probability
classification. The events themselves need not be measurable. A
measurable proxy therefore also fixes their limiting outer probability. -/
theorem probability_transfer {U V : ℕ → Set Ω} {a : ℝ}
    (he : ∀ᶠ x in inProbability P, x.2 ∈ U x.1 ↔ x.2 ∈ V x.1)
    (h : Tendsto (fun n => P.real (U n)) atTop (𝓝 a)) :
    Tendsto (fun n => P.real (V n)) atTop (𝓝 a) := by
  let E (n : ℕ) := {ω | ¬ (ω ∈ U n ↔ ω ∈ V n)}
  have hb (n) : |P.real (U n) - P.real (V n)| ≤ P.real (E n) := by
    have h₁ : U n ⊆ V n ∪ E n := fun ω hw => or_iff_not_imp_left.mpr fun hv he =>
      hv (he.mp hw)
    have h₂ : V n ⊆ U n ∪ E n := fun ω hw => or_iff_not_imp_left.mpr fun hu he =>
      hu (he.mpr hw)
    rw [abs_le]
    exact ⟨by linarith [(measureReal_mono (μ := P) h₂).trans (measureReal_union_le _ _)],
      by linarith [(measureReal_mono (μ := P) h₁).trans (measureReal_union_le _ _)]⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_inProbability.mp he _ (half_pos hε),
    Metric.tendsto_nhds.mp h _ (half_pos hε)] with n hn ha
  rw [Real.dist_eq] at ha ⊢
  have hh : P.real (E n) ≤ ε/2 := hn
  apply (abs_sub_le _ (P.real (U n)) _).trans_lt
  rw [abs_sub_comm (P.real (V n))]
  linarith [hb n]

end Rati.SLT.Phase.Contact
