/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Crossing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Deriv

/-!
# Stability of all temperature crossings

A concave energy approaching an analytic limit controls its own
derivative, including when the argument goes to infinity. Compare two
such energies with different asymptotic slopes. Each horizontal level
of the limiting difference is reached finitely often. Only finitely
many levels can have a tangency anywhere on the nonnegative ray.

Off these exceptional levels, the crossings correspond one to one,
with the same orientation. No additional root can escape to infinity.
The argument works for deterministic limits, convergence in probability
and simultaneous pathwise limits. It allows exact prior ties at zero.
-/

noncomputable section
namespace Rati.SLT.Phase.Diagram

open Filter Topology Set Real MeasureTheory

variable {I : Type*} {l : Filter I} {F G : ℝ → ℝ} {f g : I → ℝ → ℝ} {d e : ℝ}

/-- Joint limits use product filters, so the sampling index and the
temperature can vary arbitrarily relative to one another. -/
structure ProfileLimit (l : Filter I) (F : ℝ → ℝ) (f : I → ℝ → ℝ) (d : ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ F univ
  regular : ∀ᶠ i in l, Differentiable ℝ (f i)
  initial : ∀ᶠ i in l, f i 0 = F 0
  rate : Tendsto (fun t => F t / t) atTop (𝓝 d)
  value : ∀ t, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 (F t))
  terminal : Tendsto (fun z => f z.1 z.2 / z.2) (l ×ˢ atTop) (𝓝 d)
  derivative : ∀ t, Tendsto (fun z => deriv (f z.1) z.2) (l ×ˢ 𝓝 t) (𝓝 (deriv F t))
  slope : Tendsto (deriv F) atTop (𝓝 d)
  tail : Tendsto (fun z => deriv (f z.1) z.2) (l ×ˢ atTop) (𝓝 d)

private theorem fixed_value {t : ℝ}
    (hv : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 (F t))) :
    Tendsto (fun i => f i t) l (𝓝 (F t)) :=
  hv.comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The derivative convergence on compact intervals only needs local
value convergence, concavity and differentiability. -/
theorem tangent_limit (hd : Differentiable ℝ F)
    (hc : ∀ᶠ i in l, ConcaveOn ℝ univ (f i) ∧ Differentiable ℝ (f i))
    (hv : ∀ t, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 (F t))) (t : ℝ) :
    Tendsto (fun z => deriv (f z.1) z.2) (l ×ˢ 𝓝 t) (𝓝 (deriv F t)) := by
  have hl (u : ℝ) (hu : u ≠ t) :
      Tendsto (fun z => slope (f z.1) z.2 u) (l ×ˢ 𝓝 t) (𝓝 (slope F t u)) := by
    simp only [slope_def_field]
    exact (((fixed_value (hv u)).comp tendsto_fst).sub (hv t)).div
      (tendsto_const_nhds.sub tendsto_snd) (sub_ne_zero.mpr hu)
  have hs := (hd t).hasDerivAt.tendsto_slope
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨u, ht, hu⟩ := (Eventually.and (show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin)
      ((hs.mono_left (nhdsGT_le_nhdsNE _)).eventually (lt_mem_nhds ha))).exists
    filter_upwards [tendsto_fst.eventually hc, tendsto_snd.eventually (gt_mem_nhds ht),
      (hl u ht.ne').eventually (lt_mem_nhds hu)] with z h₁ h₂ h₃
    exact lt_of_lt_of_le h₃ (h₁.1.slope_le_deriv (mem_univ _) (mem_univ _) h₂ (h₁.2 _))
  intro a ha
  obtain ⟨u, ht, hu⟩ := (Eventually.and (show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin)
    ((hs.mono_left (nhdsLT_le_nhdsNE _)).eventually (gt_mem_nhds ha))).exists
  filter_upwards [tendsto_fst.eventually hc, tendsto_snd.eventually (lt_mem_nhds ht),
    (hl u ht.ne).eventually (gt_mem_nhds hu)] with z h₁ h₂ h₃
  rw [slope_comm] at h₃
  exact lt_of_le_of_lt (h₁.1.deriv_le_slope (mem_univ _) (mem_univ _) h₂ (h₁.2 _)) h₃

/-- At infinity use the secants to twice and half the current argument. -/
theorem terminal_limit
    (hc : ∀ᶠ i in l, ConcaveOn ℝ univ (f i) ∧ Differentiable ℝ (f i))
    (hv : Tendsto (fun z => f z.1 z.2 / z.2) (l ×ˢ atTop) (𝓝 d)) :
    Tendsto (fun z => deriv (f z.1) z.2) (l ×ˢ atTop) (𝓝 d) := by
  have hs : Tendsto (fun z => slope (f z.1) z.2 (2*z.2)) (l ×ˢ atTop) (𝓝 d) := by
    have ht := ((hv.comp (tendsto_fst.prodMk (tendsto_snd.const_mul_atTop
      (by norm_num : (0:ℝ) < 2)))).const_mul 2).sub hv
    rw [show 2 * d - d = d by ring] at ht
    refine ht.congr' ?_
    filter_upwards [tendsto_snd.eventually (eventually_gt_atTop (0:ℝ))] with z hz
    simp only [Function.comp_apply, slope_def_field, two_mul, add_sub_cancel_right]
    field_simp
  have hu : Tendsto (fun z => slope (f z.1) (z.2/2) z.2) (l ×ˢ atTop) (𝓝 d) := by
    refine (hs.comp (tendsto_fst.prodMk (tendsto_snd.atTop_div_const
      (by norm_num : (0:ℝ) < 2)))).congr fun z => ?_
    simp only [Function.comp_apply, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hu ?_ ?_
  · filter_upwards [tendsto_fst.eventually hc, tendsto_snd.eventually
      (eventually_gt_atTop (0:ℝ))] with z hi hz
    change (0:ℝ) < z.2 at hz
    exact hi.1.slope_le_deriv (mem_univ _) (mem_univ _) (by linarith) (hi.2 _)
  filter_upwards [tendsto_fst.eventually hc, tendsto_snd.eventually
    (eventually_gt_atTop (0:ℝ))] with z hi hz
  change (0:ℝ) < z.2 at hz
  exact hi.1.deriv_le_slope (mem_univ _) (mem_univ _) (by linarith) (hi.2 _)

namespace ProfileLimit

/-- A single concave energy gives all the required limits. -/
theorem of_concave (ha : AnalyticOnNhd ℝ F univ) (hc : ConcaveOn ℝ univ F)
    (hs : Tendsto (fun t => F t / t) atTop (𝓝 d))
    (hf : ∀ᶠ i in l, ConcaveOn ℝ univ (f i) ∧ Differentiable ℝ (f i))
    (he : ∀ᶠ i in l, f i 0 = F 0)
    (hv : ∀ t, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 (F t)))
    (ht : Tendsto (fun z => f z.1 z.2 / z.2) (l ×ˢ atTop) (𝓝 d)) :
    ProfileLimit l F f d := by
  have hd : Differentiable ℝ F := fun t => (ha t trivial).differentiableAt
  refine ⟨ha,hf.mono fun _ h => h.2,he,hs,hv,ht,tangent_limit hd hf hv,?_,terminal_limit hf ht⟩
  have v : Tendsto (fun z : ℝ × ℝ => F z.2 / z.2) (atTop ×ˢ atTop) (𝓝 d) :=
    hs.comp tendsto_snd
  have h := terminal_limit (f := fun _ : ℝ => F) (l := atTop) (d := d)
    (Eventually.of_forall fun _ => ⟨hc, hd⟩) v
  exact (h.comp (tendsto_id.prodMk tendsto_id)).congr fun _ => rfl

theorem sub (h : ProfileLimit l F f d) (k : ProfileLimit l G g e) :
    ProfileLimit l (F-G) (fun i => f i - g i) (d-e) := by
  have hF : Differentiable ℝ F := fun t => (h.analytic t trivial).differentiableAt
  have hG : Differentiable ℝ G := fun t => (k.analytic t trivial).differentiableAt
  refine ⟨h.analytic.sub k.analytic, (h.regular.and k.regular).mono fun _ he =>
    he.1.sub he.2, (h.initial.and k.initial).mono fun _ he => congrArg₂ (· - ·) he.1 he.2,
    (h.rate.sub k.rate).congr fun _ => (sub_div _ _ _).symm, fun t => (h.value t).sub (k.value t),
    (h.terminal.sub k.terminal).congr fun _ => (sub_div _ _ _).symm, ?_, ?_, ?_⟩
  · intro t
    rw [deriv_sub (hF t) (hG t)]
    refine ((h.derivative t).sub (k.derivative t)).congr' ?_
    filter_upwards [tendsto_fst.eventually (h.regular.and k.regular)] with z hz
    exact (deriv_sub (hz.1 _) (hz.2 _)).symm
  · exact (h.slope.sub k.slope).congr fun t => (deriv_sub (hF t) (hG t)).symm
  refine (h.tail.sub k.tail).congr' ?_
  filter_upwards [tendsto_fst.eventually (h.regular.and k.regular)] with z hz
  exact (deriv_sub (hz.1 _) (hz.2 _)).symm

end ProfileLimit

/-- Includes a zero-power tie. -/
def roots (F : ℝ → ℝ) (r : ℝ) : Set ℝ := {t | 0 ≤ t ∧ F t = r}

/-- Levels at which a tangent contact is possible. -/
def exceptional (F : ℝ → ℝ) : Set ℝ := F '' roots (deriv F) 0

theorem finite_roots {r : ℝ} (ha : AnalyticOnNhd ℝ F univ)
    (ht : ∀ᶠ t in atTop, r < F t) : (roots F r).Finite := by
  obtain ⟨T, hT⟩ := ht.exists_forall_of_atTop
  have hne : ¬ EqOn F (fun _ => r) univ := fun h => (hT T le_rfl).ne' (h (mem_univ _))
  have hh := (ha.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    isPreconnected_univ).resolve_left hne
  have hS := (isCompact_Icc (a := (0:ℝ)) (b := T)).finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (subset_univ _) hh)
  refine hS.subset fun t h => ⟨⟨h.1, le_of_not_gt fun hu => (hT t hu.le).ne' h.2⟩, ?_⟩
  exact fun hn => hn h.2

theorem on_compact {K : Set ℝ} {p : I → ℝ → Prop} (hK : IsCompact K)
    (h : ∀ t ∈ K, ∀ᶠ z in l ×ˢ 𝓝 t, p z.1 z.2) :
    ∀ᶠ i in l, ∀ t ∈ K, p i t := by
  have h' : ∀ᶠ z in l ×ˢ 𝓝ˢ K, p z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  exact h'.curry.mono fun _ hi => hi.self_of_nhdsSet

theorem on_tail {p : I → ℝ → Prop} (h : ∀ᶠ z in l ×ˢ (atTop : Filter ℝ), p z.1 z.2) :
    ∃ T : ℝ, ∀ᶠ i in l, ∀ t ≥ T, p i t := by
  obtain ⟨S, hS, U, hU, hu⟩ := mem_prod_iff.mp h
  obtain ⟨T, hT⟩ := mem_atTop_sets.mp hU
  exact ⟨T, Eventually.mono hS fun i hi t ht => @hu (i, t) ⟨hi, hT t ht⟩⟩

namespace ProfileLimit

variable (h : ProfileLimit l F f d) (hd : 0 < d)
include h hd

theorem grows : Tendsto F atTop atTop := by
  refine (h.rate.pos_mul_atTop hd tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact div_mul_cancel₀ _ ht.ne'

theorem diverge : Tendsto (fun z => f z.1 z.2) (l ×ˢ atTop) atTop := by
  refine (h.terminal.pos_mul_atTop hd tendsto_snd).congr' ?_
  filter_upwards [tendsto_snd.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  exact div_mul_cancel₀ _ hz.ne'

theorem finite (r : ℝ) : (roots F r).Finite :=
  finite_roots h.analytic ((h.grows hd).eventually_gt_atTop r)

/-- A finite set of exceptional log prior shifts on the entire
nonnegative temperature axis, even if the odds are not monotone. -/
theorem finite_exceptional : (exceptional F).Finite :=
  (finite_roots h.analytic.deriv (h.slope.eventually (lt_mem_nhds hd))).image F

/-- Agreement of strict rankings on closed sets away from population
ties. There is no upper cutoff on the power. -/
theorem signs {r : ℝ} {S : Set ℝ} (hs : IsClosed S)
    (hne : ∀ t ∈ S, 0 ≤ t → F t ≠ r) :
    ∀ᶠ i in l, ∀ t ∈ S, 0 ≤ t → 0 < (F t - r) * (f i t - r) := by
  have ht : ∀ᶠ z in l ×ˢ atTop, 0 < (F z.2 - r) * (f z.1 z.2 - r) := by
    filter_upwards [tendsto_snd.eventually ((h.grows hd).eventually_gt_atTop r),
      (h.diverge hd).eventually_gt_atTop r] with z hz hu
    exact mul_pos (sub_pos.mpr hz) (sub_pos.mpr hu)
  obtain ⟨T, hT⟩ := on_tail (p := fun i t => 0 < (F t-r)*(f i t-r)) ht
  have hc : ∀ᶠ i in l, ∀ t ∈ Icc 0 T ∩ S, 0 < (F t - r) * (f i t - r) := by
    apply on_compact (isCompact_Icc.inter_right hs)
    intro t hh
    have hv := ((h.analytic t trivial).continuousAt.tendsto.comp
      (tendsto_snd (f := l))).sub_const r
    exact (hv.mul ((h.value t).sub_const r)).eventually (lt_mem_nhds
      (mul_self_pos.mpr (sub_ne_zero.mpr (hne t hh.2 hh.1.1))))
  filter_upwards [hT, hc] with i hi hv t hS hp
  rcases le_total T t with ht'|ht'
  · exact hi t ht'
  · exact hv t ⟨⟨hp, ht'⟩, hS⟩

end ProfileLimit

/-! ## Observable roots in disjoint windows -/

private def point (t δ v : ℝ) := t + δ * ((4*v - 5)/3)

private theorem point_mono {δ : ℝ} (t : ℝ) (hδ : 0 < δ) : StrictMono (point t δ) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) hδ) _

private theorem point_left (t δ : ℝ) : point t δ (1/2) = t-δ := by unfold point; ring

private theorem point_right (t δ : ℝ) : point t δ 2 = t+δ := by unfold point; ring

/-- Use the population derivative only to orient the search. The
selected root is measurable, regardless of the behavior of the curve
on exceptional samples. -/
def locate (F f : ℝ → ℝ) (r δ t : ℝ) :=
  point t δ (Crossing.cut (fun v => deriv F t * (f (point t δ v) - r)) 1)

theorem measurable_locate [MeasurableSpace I] {P : Measure I} {r δ t : ℝ}
    (hf : ∀ s, AEMeasurable (fun i => f i s) P) :
    AEMeasurable (fun i => locate F (f i) r δ t) P := by
  have hc := Crossing.measurable_cut (b := fun _ => 1)
    (E := fun i v => deriv F t * (f i (point t δ v) - r))
    aemeasurable_const (P := P) (fun _ => ((hf _).sub_const _).const_mul _)
  exact (((((hc.const_mul 4).sub_const 5).div_const 3).const_mul δ).const_add t)

/-- A locally unique root with the prescribed change of sign. -/
structure Branch (F f : ℝ → ℝ) (r δ t : ℝ) : Prop where
  inside : |locate F f r δ t - t| < δ
  value : f (locate F f r δ t) = r
  transverse : 0 < deriv F t * deriv f (locate F f r δ t)
  oriented : StrictMonoOn (fun s => deriv F t * (f s - r)) (Icc (t - δ) (t + δ))

variable {r δ t : ℝ}

namespace Branch

theorem mem (h : Branch F G r δ t) : locate F G r δ t ∈ Icc (t - δ) (t + δ) := by
  have hs := abs_lt.mp h.inside
  constructor <;> linarith

theorem unique (h : Branch F G r δ t) {u : ℝ} (hu : u ∈ Icc (t - δ) (t + δ)) (he : G u = r) :
    u = locate F G r δ t :=
  h.oriented.injOn hu h.mem (by rw [he, h.value])

theorem switch (h : Branch F G r δ t) {u : ℝ} (hu : u ∈ Icc (t - δ) (t + δ)) :
    (deriv F t * (G u - r) < 0 ↔ u < locate F G r δ t) ∧
    (0 < deriv F t * (G u - r) ↔ locate F G r δ t < u) := by
  simpa only [h.value, sub_self, mul_zero] using
    And.intro (h.oriented.lt_iff_lt hu h.mem) (h.oriented.lt_iff_lt h.mem hu)

theorem nonnegative (h : Branch F G r δ t) (he : G 0 = F 0)
    (hr : F t = r) (hd : t = 0 ∨ δ < t) : 0 ≤ locate F G r δ t := by
  rcases hd with rfl|hd
  · have hp := (abs_nonneg _).trans_lt h.inside
    exact (h.unique (show (0:ℝ) ∈ Icc (0-δ) (0+δ) from ⟨by linarith, by linarith⟩)
      (he.trans hr)).le
  exact (sub_nonneg.mpr hd.le).trans h.mem.1

theorem of_sign (hδ : 0 < δ) (hf : Differentiable ℝ G)
    (hs : ∀ u ∈ Icc (t - δ) (t + δ), 0 < deriv F t * deriv G u)
    (hl : deriv F t * (G (t - δ) - r) < 0) (hr : 0 < deriv F t * (G (t + δ) - r)) :
    Branch F G r δ t := by
  let H := fun s => deriv F t * (G s - r)
  have hc : Continuous H := continuous_const.mul (hf.continuous.sub continuous_const)
  have hm : StrictMonoOn H (Icc (t - δ) (t + δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro u hu
    rw [show deriv H u = deriv F t * deriv G u from
      (((hf u).hasDerivAt.sub_const r).const_mul _).deriv]
    exact hs u (interior_subset hu)
  have hm' := point_mono t hδ
  have hb : MapsTo (point t δ) (Icc (1/2) 2) (Icc (t - δ) (t + δ)) := by
    rw [← point_left, ← point_right]
    exact hm'.monotone.mapsTo_Icc
  have he : Crossing.Switch (H ∘ point t δ) 1 := by
    refine Crossing.of_sign one_pos (hc.comp (by unfold point; fun_prop)).continuousOn
      (hm.comp (hm'.strictMonoOn _) (by simpa only [mul_one] using hb)) ?_ ?_
    · simpa only [Function.comp_apply, point_left] using hl
    simpa only [Function.comp_apply, point_right, mul_one] using hr
  have hv : locate F G r δ t ∈ Ioo (t - δ) (t + δ) := by
    rw [← point_left, ← point_right]
    exact ⟨hm' he.interior.1,
      hm' (show Crossing.cut (H ∘ point t δ) 1 < 2 by simpa using he.interior.2)⟩
  have hn : deriv F t ≠ 0 := left_ne_zero_of_mul (hs _ (Ioo_subset_Icc_self hv)).ne'
  refine ⟨abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_,
    hs _ (Ioo_subset_Icc_self hv), hm⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.zero).resolve_left hn)

end Branch

private theorem rectangle {p : I → ℝ → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 t, p z.1 z.2) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ u ∈ Icc (t - δ) (t + δ), p i u := by
  obtain ⟨S, hS, U, hU, hu⟩ := mem_prod_iff.mp h
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Ioo_mem_nhdsGT he] with δ hδ
  filter_upwards [hS] with i hi u hv
  have hh : u ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, hv.2, hδ.2]
  exact @hu (i, u) ⟨hi, hε hh⟩

namespace ProfileLimit

variable (h : ProfileLimit l F f d)
include h

theorem fixed (t : ℝ) : Tendsto (fun i => f i t) l (𝓝 (F t)) :=
  fixed_value (h.value t)

theorem branches (ht : deriv F t ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in l, Branch F (f i) (F t) δ t := by
  have hp := mul_self_pos.mpr ht
  have hh : ∀ᶠ u in 𝓝 t, 0 < deriv F t * deriv F u :=
    ((h.analytic.deriv t trivial).continuousAt.tendsto.const_mul _).eventually (lt_mem_nhds hp)
  have h₁ := rectangle (l := pure ()) (p := fun _ u => 0 < deriv F t * deriv F u)
    (tendsto_snd.eventually hh)
  have h₂ := rectangle (p := fun i u => 0 < deriv F t * deriv (f i) u)
    (((h.derivative t).const_mul _).eventually (lt_mem_nhds hp))
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with δ hF hf (hδ : 0 < δ)
  have hd : Differentiable ℝ F := fun u => (h.analytic u trivial).differentiableAt
  have hm : StrictMonoOn (fun u => deriv F t * F u) (Icc (t - δ) (t + δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul hd.continuous).continuousOn
    intro u hu
    change 0 < deriv (fun y => deriv F t * F y) u
    rw [deriv_const_mul _ (hd u)]
    exact (show ∀ v ∈ Icc (t - δ) (t + δ), 0 < deriv F t * deriv F v from hF)
      _ (interior_subset hu)
  have h0 : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hl : deriv F t * (F (t-δ) - F t) < 0 := by
    rw [mul_sub, sub_neg]
    exact hm (left_mem_Icc.mpr (by linarith)) h0 (by linarith)
  have hr : 0 < deriv F t * (F (t+δ) - F t) := by
    rw [mul_sub, sub_pos]
    exact hm h0 (right_mem_Icc.mpr (by linarith)) (by linarith)
  filter_upwards [hf, h.regular,
    (((h.fixed (t-δ)).sub_const _).const_mul _).eventually (gt_mem_nhds hl),
    (((h.fixed (t+δ)).sub_const _).const_mul _).eventually (lt_mem_nhds hr)] with i hi hr hu hv
  exact Branch.of_sign hδ hr hi hu hv

omit h in
theorem consistent (hδ : 0 < δ) (ht : deriv F t ≠ 0) (h : ProfileLimit l F f d)
    (hb : ∀ᶠ i in l, Branch F (f i) (F t) δ t) :
    Tendsto (fun i => locate F (f i) (F t) δ t) l (𝓝 t) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s, ⟨hs, hu⟩, h'⟩ := (Eventually.and
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 (min δ ε) from Ioo_mem_nhdsGT (lt_min hδ hε))
    (h.branches ht)).exists
  filter_upwards [hb, h'] with i hi hv
  rw [Real.dist_eq, ← hi.unique (u := locate F (f i) (F t) s t) _ hv.value]
  · exact hv.inside.trans (lt_min_iff.mp hu).2
  have hh := abs_lt.mp hv.inside
  constructor <;> linarith [(lt_min_iff.mp hu).1]

variable (hd : 0 < d)
include hd

/-- Exclude every window around the population crossings. Everywhere
else the empirical and population rankings eventually agree. -/
theorem outside (r : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ u ≥ 0, (∀ t ∈ roots F r, δ ≤ |u - t|) →
      0 < (F u - r) * (f i u - r) := by
  let S := {u | ∀ t ∈ roots F r, δ ≤ |u - t|}
  have hs : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have ht := h.signs hd (r := r) hs fun t h' ht he => by
    have hh := h' t ⟨ht, he⟩
    exact hδ.not_ge (by simpa only [sub_self, abs_zero] using hh)
  exact ht.mono fun _ hi u hu he => hi u he hu

/-- Every crossing on the whole ray is paired with a nearby one,
including a possible root at zero. Arbitrarily small fixed windows
work simultaneously. A simple root may be decreasing or increasing. -/
theorem matching (hr : r ∉ exceptional F) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in l,
      BijOn (locate F (f i) r δ) (roots F r) (roots (f i) r) ∧
      StrictMonoOn (locate F (f i) r δ) (roots F r) ∧
      ∀ t ∈ roots F r, Branch F (f i) r δ t := by
  have h₀ := h.finite hd r
  have hb : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ roots F r,
      (t = 0 ∨ δ < t) ∧ (∀ u ∈ roots F r, t < u → 2*δ < u-t) ∧
      ∀ᶠ i in l, Branch F (f i) r δ t := by
    refine h₀.eventually_all.mpr fun t ht => ?_
    have hd' : deriv F t ≠ 0 := fun he => hr ⟨t, ⟨ht.1, he⟩, ht.2⟩
    have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), t = 0 ∨ δ < t := by
      rcases ht.1.eq_or_lt with he|hp
      · exact Eventually.of_forall fun _ => Or.inl he.symm
      filter_upwards [Ioo_mem_nhdsGT hp] with _ hu
      exact Or.inr hu.2
    have hv : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ u ∈ roots F r, t < u → 2*δ < u-t := by
      refine h₀.eventually_all.mpr fun u _ => ?_
      by_cases hu : t < u
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < (u-t)/2 by linarith)] with δ hδ _
        linarith [hδ.2]
      exact Eventually.of_forall fun _ hp => False.elim (hu hp)
    have hl := h.branches hd'
    rw [ht.2] at hl
    exact hs.and (hv.and hl)
  filter_upwards [self_mem_nhdsWithin, hb] with δ (hδ : 0 < δ) hy
  filter_upwards [h.initial, h.outside hd r hδ, h₀.eventually_all.mpr fun t ht => (hy t ht).2.2]
    with i hi ho hb'
  have hm : StrictMonoOn (locate F (f i) r δ) (roots F r) := by
    intro t ht u hu htu
    have he := (hy t ht).2.1 u hu htu
    linarith [(hb' t ht).mem.2, (hb' u hu).mem.1]
  refine ⟨⟨?_, hm.injOn, ?_⟩, hm, hb'⟩
  · intro t ht
    exact ⟨(hb' t ht).nonnegative hi ht.2 (hy t ht).1, (hb' t ht).value⟩
  intro u hu
  have he : ¬ ∀ t ∈ roots F r, δ ≤ |u - t| := by
    intro he
    have h' := ho u hu.1 he
    simp [hu.2] at h'
  push Not at he
  obtain ⟨t, ht, hh⟩ := he
  refine ⟨t, ht, ((hb' t ht).unique ?_ hu.2).symm⟩
  constructor <;> linarith [abs_lt.mp hh]

end ProfileLimit

/-- Continuous extension of a secant to two equal arguments. -/
def chord (G : ℝ → ℝ) (t u : ℝ) :=
  if u = t then deriv G t else (G u - G t) / (u - t)

theorem chord_mul (G : ℝ → ℝ) (t u : ℝ) :
    chord G t u * (u-t) = G u - G t := by
  unfold chord
  split
  · next h => simp [h]
  · next h => exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem chord_eq (hd : Differentiable ℝ G) (t u : ℝ) :
    ∃ v, min t u ≤ v ∧ |v-t| ≤ |u-t| ∧ chord G t u = deriv G v := by
  rcases lt_trichotomy t u with h|rfl|h
  · obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope G h hd.continuous.continuousOn hd.differentiableOn
    rw [abs_of_pos (sub_pos.mpr h)]
    refine ⟨v, (min_le_left _ _).trans hv.1.le, ?_, by rw [chord, ite_eq_right h.ne', he]⟩
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2]
  · exact ⟨t, min_le_left _ _, le_rfl, by simp [chord]⟩
  obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope G h hd.continuous.continuousOn hd.differentiableOn
  rw [abs_of_neg (sub_neg.mpr h)]
  refine ⟨v, (min_le_right _ _).trans hv.1.le, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [hv.1, hv.2]
  rw [chord, ite_eq_right h.ne, he, ← neg_div_neg_eq, neg_sub, neg_sub]

namespace ProfileLimit

variable (h : ProfileLimit l F f d)
include h

theorem chord_limit {u : I → ℝ} (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => chord (f i) t (u i)) l (𝓝 (deriv F t)) := by
  refine tendsto_def.mpr fun S hs => ?_
  obtain ⟨T, hT, U, hU, h'⟩ := mem_prod_iff.mp ((h.derivative t) hs)
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [h.regular, hT, Metric.tendsto_nhds.mp hu ε he] with i hi ht hu
  obtain ⟨v, _, hv, hv'⟩ := chord_eq hi t (u i)
  rw [mem_preimage, hv']
  rw [Real.dist_eq] at hu
  exact @h' (i, v) ⟨ht, hε (by rw [Metric.mem_ball, Real.dist_eq]; exact hv.trans_lt hu)⟩

/-- Exact location formula with a denominator converging to the slope.
Even when the numerator vanishes there is no division by a small
random perturbation. -/
theorem displacement (hδ : 0 < δ) (ht : deriv F t ≠ 0)
    (hb : ∀ᶠ i in l, Branch F (f i) (F t) δ t) :
    ∃ a : I → ℝ, Tendsto a l (𝓝 (deriv F t)) ∧ ∀ᶠ i in l,
      locate F (f i) (F t) δ t - t = (F t - f i t) / a i := by
  have hl := h.chord_limit (h.consistent hδ ht hb)
  refine ⟨_, hl, ?_⟩
  filter_upwards [hb, hl.eventually_ne ht] with i hi ha
  rw [eq_div_iff ha, mul_comm, chord_mul, hi.value]

end ProfileLimit

/-- A unique upward switch on the entire nonnegative temperature ray. -/
structure Global (G : ℝ → ℝ) (r t : ℝ) : Prop where
  pos : 0 < t
  value : G t = r
  below : ∀ u ≥ 0, u < t → G u < r
  above : ∀ u > t, r < G u

namespace Global

theorem unique (h : Global G r t) {u : ℝ} (hu : 0 ≤ u) (he : G u = r) : u = t :=
  le_antisymm (le_of_not_gt fun h' => (h.above u h').ne' he)
    (le_of_not_gt fun h' => (h.below u hu h').ne he)

theorem order (h : Global G r t) {u : ℝ} (hu : 0 ≤ u) :
    (G u < r ↔ u < t) ∧ (r < G u ↔ t < u) := by
  constructor
  · exact ⟨fun h' => lt_of_not_ge fun he => he.eq_or_lt.elim
      (fun he' => h'.ne (he' ▸ h.value)) (fun he' => h'.not_ge (h.above _ he').le), h.below _ hu⟩
  exact ⟨fun h' => lt_of_not_ge fun he => he.eq_or_lt.elim
    (fun he' => h'.ne' (he'.symm ▸ h.value)) (fun he' => h'.not_ge (h.below _ hu he').le),h.above _⟩

end Global

/-- A search interval known from the shift and the asymptotic slope. -/
def highRoot (G : ℝ → ℝ) (r d : ℝ) :=
  Crossing.cut (fun u => G u - r) (r/d)

namespace ProfileLimit

variable (h : ProfileLimit l F f d) (hd : 0 < d)
include h hd

/-- All sufficiently large shifts on one common event. This also
applies to arbitrarily fast growing or adaptively chosen shifts. -/
theorem high :
    ∃ R : ℝ, ∀ᶠ i in l, ∀ r ≥ R, Global (f i) r (highRoot (f i) r d) ∧
      highRoot (f i) r d ∈ Ioo (r/d/2) (2*(r/d)) := by
  have ht : ∀ᶠ z in l ×ˢ atTop,
      0 < z.2 ∧ 0 < deriv (f z.1) z.2 ∧ d/2 < f z.1 z.2 / z.2 ∧ f z.1 z.2 / z.2 < 2*d := by
    exact (tendsto_snd.eventually (eventually_gt_atTop 0)).and
      ((h.tail.eventually (lt_mem_nhds hd)).and ((h.terminal.eventually
        (lt_mem_nhds (half_lt_self hd))).and (h.terminal.eventually (gt_mem_nhds (by linarith)))))
  obtain ⟨T, hT⟩ := on_tail (p := fun i t => 0 < t ∧ 0 < deriv (f i) t ∧
    d/2 < f i t / t ∧ f i t / t < 2*d) ht
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (h.analytic t trivial).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hc.continuousOn
  have hb : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, f i t < M + 1 := by
    apply on_compact isCompact_Icc
    exact fun t ht => (h.value t).eventually (gt_mem_nhds
      (lt_add_of_le_of_pos (hM (mem_image_of_mem _ ht)) one_pos))
  refine ⟨max (M+1) (2*d*T), ?_⟩
  filter_upwards [hT, hb, h.regular] with i hi he hf r hr
  obtain ⟨hm, hr⟩ := max_le_iff.mp hr
  have hu : T ≤ r/d/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ hd]
    nlinarith
  have hp := (hi T le_rfl).1
  have hp' : 0 < r/d := by linarith
  have hv : T ≤ 2*(r/d) := by linarith
  have hmono : StrictMonoOn (f i) (Ici T) := strictMonoOn_of_deriv_pos (convex_Ici _)
    hf.continuous.continuousOn (fun t ht => (hi t (interior_subset ht)).2.1)
  have hs : Crossing.Switch (fun t => f i t - r) (r/d) := by
    apply Crossing.of_sign hp' (hf.continuous.sub continuous_const).continuousOn
    · exact fun x hx y hy hy' => sub_lt_sub_right (hmono (hu.trans hx.1)
        (hu.trans hy.1) hy') _
    · rw [Pi.sub_apply, sub_neg]
      have h₁ := (div_lt_iff₀ (hp.trans_le hu)).mp (hi _ hu).2.2.2
      rwa [show 2*d*(r/d/2) = r by field_simp] at h₁
    rw [Pi.sub_apply, sub_pos]
    have h₁ := (lt_div_iff₀ (hp.trans_le hv)).mp (hi _ hv).2.2.1
    rwa [show d/2*(2*(r/d)) = r by field_simp] at h₁
  have hs' : T < highRoot (f i) r d := hu.trans_lt hs.interior.1
  have hv' : f i (highRoot (f i) r d) = r := sub_eq_zero.mp hs.zero
  refine ⟨⟨hp.trans hs', hv', ?_, ?_⟩, hs.interior⟩
  · intro u hu hx
    rcases le_total T u with htu|htu
    · exact (hmono htu hs'.le hx).trans_eq hv'
    exact (he u ⟨hu, htu⟩).trans_le hm
  intro u hx
  exact hv'.symm.trans_lt (hmono hs'.le (hs'.trans hx).le hx)

theorem high_limit {s : I → ℝ} (hs : Tendsto s l atTop) :
    Tendsto (fun i => highRoot (f i) (s i) d) l atTop ∧
    Tendsto (fun i => highRoot (f i) (s i) d / s i) l (𝓝 (1/d)) := by
  obtain ⟨R, hR⟩ := h.high hd
  have hu := (hR.and (hs.eventually_ge_atTop R)).mono fun i hi => hi.1 _ hi.2
  have ht := tendsto_atTop_mono' _ (hu.mono fun _ h => h.2.1.le)
    ((hs.atTop_div_const hd).atTop_div_const (by norm_num))
  refine ⟨ht, ?_⟩
  have hl := (h.terminal.comp (tendsto_id.prodMk ht)).inv₀ hd.ne'
  rw [one_div]
  refine hl.congr' ?_
  filter_upwards [hu] with i hi
  simp only [Function.comp_apply, id_eq, hi.1.value, inv_div]

omit hd in
theorem stationary {J : Type*} (k : Filter J) :
    ProfileLimit k F (fun _ => F) d := by
  have hd := fun t => (h.analytic t trivial).differentiableAt
  exact ⟨h.analytic, Eventually.of_forall fun _ => hd, Eventually.of_forall fun _ => rfl,
    h.rate, fun t => (hd t).continuousAt.tendsto.comp tendsto_snd,
    h.rate.comp tendsto_snd, fun t =>
      (h.analytic.deriv t trivial).continuousAt.tendsto.comp tendsto_snd,
    h.slope, h.slope.comp tendsto_snd⟩

omit hd in
theorem chord_tail {s u : I → ℝ} (hs : Tendsto s l atTop) (hu : Tendsto u l atTop) :
    Tendsto (fun i => chord (f i) (s i) (u i)) l (𝓝 d) := by
  refine tendsto_def.mpr fun S hS => ?_
  obtain ⟨T, hT⟩ := on_tail (p := fun i t => deriv (f i) t ∈ S) (h.tail hS)
  filter_upwards [h.regular, hT, hs.eventually_ge_atTop T, hu.eventually_ge_atTop T]
    with i hi ht hs hu
  obtain ⟨v, hv, _, he⟩ := chord_eq hi (s i) (u i)
  rw [mem_preimage, he]
  exact ht v ((le_min hs hu).trans hv)

/-- Inversion without any restriction on the proposed temperature
except nonnegativity. This works even far above the sample size. -/
theorem high_iff {s u : I → ℝ} (hs : Tendsto s l atTop) (hp : ∀ᶠ i in l, 0 ≤ u i) (a : ℝ) :
    Tendsto (fun i => f i (u i) - s i) l (𝓝 a) ↔
      Tendsto (fun i => u i - highRoot (f i) (s i) d) l (𝓝 (a/d)) := by
  obtain ⟨R, hR⟩ := h.high hd
  have he := (hR.and (hs.eventually_ge_atTop R)).mono fun i hi => (hi.1 _ hi.2).1.value
  have ht := (h.high_limit hd hs).1
  constructor
  · intro hy
    have hv : Tendsto (fun i => f i (u i)) l atTop := by
      simpa only [sub_add_cancel] using hy.add_atTop hs
    have hu : Tendsto u l atTop := by
      refine tendsto_atTop.mpr fun T => ?_
      have hc : Continuous F := continuous_iff_continuousAt.mpr fun t =>
        (h.analytic t trivial).continuousAt
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hc.continuousOn
      have hb : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, f i t < M + 1 := by
        apply on_compact isCompact_Icc
        exact fun t ht => (h.value t).eventually (gt_mem_nhds
          (lt_add_of_le_of_pos (hM (mem_image_of_mem _ ht)) one_pos))
      filter_upwards [hp, hb, hv.eventually_ge_atTop (M+1)] with i hi hb hv
      exact le_of_not_gt fun hu => (hb _ ⟨hi, hu.le⟩).not_ge hv
    have hl := h.chord_tail ht hu
    refine (hy.div hl hd.ne').congr' ?_
    filter_upwards [he, hl.eventually_ne hd.ne'] with i hi hi'
    rw [Pi.div_apply, div_eq_iff hi', mul_comm, chord_mul, hi]
  intro hy
  have hu : Tendsto u l atTop := by simpa only [sub_add_cancel] using hy.add_atTop ht
  have hl := (h.chord_tail ht hu).mul hy
  rw [mul_div_cancel₀ _ hd.ne'] at hl
  refine hl.congr' ?_
  filter_upwards [he] with i hi
  rw [chord_mul, hi]

end ProfileLimit

/-- Other components change the normalization but do not affect the
switch between a specified pair. -/
theorem Global.posterior_switch {J : Type*} [Fintype J] [Nonempty J] {u : ℝ}
    (h : Global G r t) (hu : 0 ≤ u) (E : J → ℝ) (i j : J) (he : G u - r = E i - E j) :
    (posterior E j < posterior E i ↔ u < t) ∧
    (posterior E i = posterior E j ↔ u = t) ∧
    (posterior E i < posterior E j ↔ t < u) := by
  rw [← (h.order hu).1, ← (h.order hu).2, preferred_iff, preferred_iff, posterior_apply,
    posterior_apply, div_left_inj₀ (partition_pos _).ne', exp_eq_exp, neg_inj]
  refine ⟨by constructor <;> intro <;> linarith, ⟨fun h' => h.unique hu (by linarith), ?_⟩,
    by constructor <;> intro <;> linarith⟩
  rintro rfl
  linarith [h.value]

end Rati.SLT.Phase.Diagram
