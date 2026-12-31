/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Diagram
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Support

/-!
# Exact interpolation by changing priors away from their optima

The attainable increments of a finite moment vector form a convex
cone. At every point of support off a protected level, local smooth
bumps approximate evaluation. If the common evaluations span, the
cones for **all** the measures contain the same open set. This turns
the approximation into exact interpolation by nonnegative smooth
increments, leaving a neighborhood of each protected level unchanged.

In particular, the exponential monomials for distinct pairs of time
and derivative order span on every set with a finite accumulation
point. The application to priors takes the measures to be the laws
of the population losses.
-/

noncomputable section
namespace Rati.SLT.Phase.Interpolation

open Filter Topology MeasureTheory Real Set
open scoped ContDiff

variable {I J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Allowed changes are smooth, nonnegative, compactly supported,
and identically zero on a neighborhood of the protected loss L. -/
structure Bump (L : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  nonneg : ∀ x, 0 ≤ f x
  fixed : f =ᶠ[𝓝 L] 0

namespace Bump

variable {L : ℝ} {f g : ℝ → ℝ}

theorem zero : Bump L 0 := ⟨contDiff_const, by simp [HasCompactSupport], fun _ => le_rfl,
  EventuallyEq.rfl⟩

theorem add (hf : Bump L f) (hg : Bump L g) : Bump L (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact, fun x => add_nonneg (hf.nonneg x)
    (hg.nonneg x), by simpa only [add_zero] using hf.fixed.add hg.fixed⟩

theorem scale (hf : Bump L f) {c : ℝ} (hc : 0 ≤ c) : Bump L (c • f) := by
  refine ⟨contDiff_const.mul hf.smooth, ?_, fun x => mul_nonneg hc (hf.nonneg x), ?_⟩
  · exact HasCompactSupport.mul_left (f := fun _ => c) hf.compact
  filter_upwards [hf.fixed] with x hx
  exact (congrArg (c * ·) hx).trans (mul_zero _)

theorem integrable (hf : Bump L f) {Φ : ℝ → E} (h : Continuous Φ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun x => f x • Φ x) μ :=
  (hf.smooth.continuous.smul h).integrable_of_hasCompactSupport hf.compact.smul_right

end Bump

/-- Moment increments attainable without changing the prior locally. -/
def cone (μ : Measure ℝ) (L : ℝ) (Φ : ℝ → E) : Set E :=
  {z | ∃ f, Bump L f ∧ (∫ x, f x • Φ x ∂μ) = z}

variable {μ : Measure ℝ} {Φ : ℝ → E} {L : ℝ}

theorem zero_mem : 0 ∈ cone μ L Φ := by
  exact ⟨0, Bump.zero, by simp⟩

theorem smul_mem {c : ℝ} (hc : 0 ≤ c) {z : E} (hz : z ∈ cone μ L Φ) :
    c • z ∈ cone μ L Φ := by
  obtain ⟨f, hf, rfl⟩ := hz
  refine ⟨_, hf.scale hc, ?_⟩
  simp_rw [Pi.smul_apply, smul_assoc, integral_smul]

variable [IsFiniteMeasure μ]

theorem convex (h : Continuous Φ) : Convex ℝ (cone μ L Φ) := by
  intro x hx y hy a b ha hb _
  obtain ⟨f, hf, he⟩ := smul_mem ha hx
  obtain ⟨g, hg, he'⟩ := smul_mem hb hy
  rw [← he, ← he']
  refine ⟨_, hf.add hg, ?_⟩
  simp_rw [Pi.add_apply, add_smul]
  exact integral_add (hf.integrable h μ) (hg.integrable h μ)

variable [FiniteDimensional ℝ E]

/-- A normalized smooth bump concentrates its moments near Φ(x).
The support point need not have positive mass. -/
theorem mem_closure (h : Continuous Φ) {x : ℝ} (hx : x ∈ μ.support) (hne : x ≠ L) :
    Φ x ∈ closure (cone μ L Φ) := by
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  let S := {z | dist (Φ z) (Φ x) < ε/2} ∩ {L}ᶜ
  have hs : S ∈ 𝓝 x :=
    inter_mem (h.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos he)))
      (isClosed_singleton.isOpen_compl.mem_nhds hne)
  obtain ⟨f, hf, hc, hd, hp, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  have hL : L ∉ tsupport f := fun hl => (hf hl).2 rfl
  have hm : Bump L f := by
    refine ⟨hd, hc, fun y => (hp (mem_range_self y)).1, ?_⟩
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hL] with y hy
    exact not_ne_iff.mp (fun hn => hy (subset_closure hn))
  have hi := hd.continuous.integrable_of_hasCompactSupport (μ := μ) hc
  have hv : 0 < ∫ z, f z ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hm.nonneg hi]
    exact (Measure.mem_support_iff_forall x).mp hx _ (hd.continuous.continuousAt.eventually_ne
      (by rw [h1]; exact one_ne_zero))
  let c := (∫ z, f z ∂μ)⁻¹
  have hg := hm.scale (inv_pos.mpr hv).le
  let g := c • f
  have hu : ∫ z, g z ∂μ = 1 := by
    simp only [g, c, Pi.smul_apply, smul_eq_mul, integral_const_mul, inv_mul_cancel₀ hv.ne']
  refine ⟨_, show (∫ z, g z • Φ z ∂μ) ∈ cone μ L Φ from ⟨g, hg, rfl⟩, ?_⟩
  have eq : (∫ z, g z • Φ x ∂μ) = Φ x := by rw [integral_smul_const, hu, one_smul]
  rw [dist_eq_norm, ← eq, ← integral_sub (hg.integrable continuous_const μ) (hg.integrable h μ)]
  have hh := hg.smooth.continuous.integrable_of_hasCompactSupport (μ := μ) hg.compact
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hh.mul_const (ε / 2)) ?_) ?_
  · refine Eventually.of_forall fun y => ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg y)]
    by_cases hy : f y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left ?_ (hg.nonneg y)
    rw [← dist_eq_norm, dist_comm]
    exact (hf (subset_closure hy)).1.le
  rw [integral_mul_const, hu, one_mul]
  exact half_lt_self he

/-- A point of the common moment interior belongs to the interior
of every cone. The argument needs only finite-dimensional separation. -/
private theorem interior_mem {A V : Set E} (h : Convex ℝ A)
    (he : affineSpan ℝ V = ⊤) (hv : V ⊆ closure A) :
    interior (convexHull ℝ V) ⊆ interior A := by
  have hh : affineSpan ℝ A = ⊤ := by
    have hs : closure A ⊆ (affineSpan ℝ A : Set E) :=
      closure_minimal (subset_affineSpan ℝ _) (affineSpan ℝ A).isClosed_of_finiteDimensional
    apply top_unique
    rw [← he]
    exact affineSpan_le.mpr (hv.trans hs)
  rw [← h.interior_closure_eq_interior_of_nonempty_interior
    (h.interior_nonempty_iff_affineSpan_eq_top.mpr hh)]
  exact interior_mono (convexHull_min hv h.closure)

/-- An open set of targets independent of the choice of prior.
A large common multiple absorbs **any** fixed vector correction.
Thus the contribution of an existing prior can be retained exactly. -/
theorem open_cone {S : Set ℝ} (h : Continuous Φ)
    (hs : Submodule.span ℝ (Φ '' S) = ⊤) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧
      ∀ (ν : Measure ℝ) (_ : IsFiniteMeasure ν) (a : ℝ), S ⊆ ν.support → a ∉ S →
      ∀ v ∈ U, ∀ z : E, ∀ᶠ c : ℝ in atTop, c • v + z ∈ cone ν a Φ := by
  let V := insert (0 : E) (Φ '' S)
  have he : affineSpan ℝ V = ⊤ := by
    unfold V
    rw [affineSpan_insert_zero, hs, Submodule.toAffineSubspace_top]
  refine ⟨interior (convexHull ℝ V), isOpen_interior,
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr he, ?_⟩
  intro ν hν a hS ha v hv z
  have hk : V ⊆ closure (cone ν a Φ) := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact subset_closure zero_mem
    exact mem_closure h (hS hx) (fun hh => ha (hh ▸ hx))
  have hm := interior_mem (convex h) he hk hv
  have ht : Tendsto (fun c : ℝ => v + c⁻¹ • z) atTop (𝓝 v) := by
    simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := v)).add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := z)))
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hm), eventually_gt_atTop 0]
    with c hc hc'
  simpa only [smul_add, smul_smul, mul_inv_cancel₀ hc'.ne', one_smul] using smul_mem hc'.le hc

/-- Common exact targets for an arbitrary finite collection of prior
measures. Each measure has its own protected level and its own
unperturbed contribution. -/
theorem interpolation {S : Set ℝ} (h : Continuous Φ)
    (hs : Submodule.span ℝ (Φ '' S) = ⊤) [Finite I]
    (ν : I → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] (l : I → ℝ)
    (hS : ∀ i, S ⊆ (ν i).support) (hl : ∀ i, l i ∉ S) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧
      ∀ v : I → E, (∀ i, v i ∈ U) → ∀ z : I → E, ∀ᶠ c : ℝ in atTop,
        ∃ f : I → ℝ → ℝ, (∀ i, Bump (l i) (f i)) ∧
          ∀ i, (∫ x, f i x • Φ x ∂ν i) = c • v i + z i := by
  obtain ⟨U, hu, hn, hh⟩ := open_cone h hs
  refine ⟨U, hu, hn, fun v hv z => ?_⟩
  filter_upwards [eventually_all.mpr fun i =>
    hh (ν i) inferInstance (l i) (hS i) (hl i) (v i) (hv i) (z i)] with c hc
  choose f hf he using hc
  exact ⟨f, hf, he⟩

/-! ## Laplace moments and derivatives -/

/-- The signed derivative kernels, with the sign removed. Times need
not be distinct if the orders are different. -/
def probe (t : J → ℝ) (p : J → ℕ) (x : ℝ) (j : J) := x ^ p j * exp (-(t j * x))

theorem continuous_probe [Finite J] (t : J → ℝ) (p : J → ℕ) : Continuous (probe t p) := by
  unfold probe
  fun_prop

private theorem negligible {t u : ℝ} {p k : ℕ} (h : t < u ∨ (t = u ∧ k < p)) :
    Tendsto (fun x : ℝ => (x ^ k * exp (-(u * x))) / (x ^ p * exp (-(t * x))))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x ^ ((k:ℝ) - p) * exp (-(u-t) * x)) atTop (𝓝 0) := by
    rcases h with h | ⟨rfl, h⟩
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (sub_pos.mpr h)
    have hh : (0:ℝ) < p - (k:ℝ) := sub_pos.mpr (by exact_mod_cast h)
    simpa only [neg_sub, sub_self, neg_zero, zero_mul, exp_zero, mul_one] using
      tendsto_rpow_neg_atTop hh
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [rpow_sub hx, rpow_natCast, rpow_natCast,
    show -(u-t) * x = -(u*x) - -(t*x) by ring, exp_sub, div_mul_div_comm]

variable [Fintype J] {t : J → ℝ} {p : J → ℕ}

/-- Strip off the slowest exponential, breaking any tie by the
largest polynomial power. -/
theorem independent (hp : Function.Injective fun i => (t i, p i)) {c : J → ℝ}
    (he : ∀ x : ℝ, ∑ j, probe t p x j * c j = 0) : c = 0 := by
  classical
  by_contra hn
  let A := Finset.univ.filter fun i => c i ≠ 0
  have ha (i) : i ∈ A ↔ c i ≠ 0 := by simp [A]
  have hA : A.Nonempty := by
    by_contra! hh
    apply hn
    exact funext fun i => not_ne_iff.mp fun hi => Finset.notMem_empty i (hh ▸ (ha i).mpr hi)
  obtain ⟨a, h₁, hmin⟩ := Finset.exists_min_image A t hA
  let B := A.filter fun i => t i = t a
  obtain ⟨b, h₂, hmax⟩ := Finset.exists_max_image B p ⟨a, Finset.mem_filter.mpr ⟨h₁, rfl⟩⟩
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp h₂
  have ht : Tendsto (fun x => ∑ j, (probe t p x j / probe t p x b) * c j)
      atTop (𝓝 (∑ j : J, if j = b then c j else 0)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    split_ifs with hj
    · subst j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [div_self (by unfold probe; positivity), one_mul]
    by_cases hc : c j = 0
    · simp [hc]
    have hw : t b < t j ∨ (t b = t j ∧ p j < p b) := by
      have hj' := (ha j).mpr hc
      rcases (hmin j hj').eq_or_lt with ht|ht
      · exact .inr ⟨hb'.trans ht, (hmax j (Finset.mem_filter.mpr ⟨hj', ht.symm⟩)).lt_of_ne
          fun e => hj (hp (Prod.ext (hb'.trans ht).symm e))⟩
      exact .inl (hb' ▸ ht)
    simpa only [zero_mul, probe] using (negligible hw).mul_const (c j)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ht
  apply (ha b).mp hb
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun x => ?_)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, he, zero_div]

omit [Fintype J] in
/-- On any common support with an accumulation point, finite
Laplace probes of distinct time and order span the full target. -/
theorem span [Finite J] {S : Set ℝ} {x : ℝ} (hs : ∃ᶠ y in 𝓝[≠] x, y ∈ S)
    (hp : Function.Injective fun i => (t i, p i)) :
    Submodule.span ℝ (probe t p '' S) = ⊤ := by
  let := Fintype.ofFinite J
  by_contra hn
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let c i := L (Pi.basisFun ℝ J i)
  have he (z) : L z = ∑ j, z j * c j := by
    have h := congrArg L ((Pi.basisFun ℝ J).sum_repr z)
    simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, c] using h.symm
  let f y := ∑ j, probe t p y j * c j
  have ha : AnalyticOnNhd ℝ f univ := by
    intro y _
    unfold f probe
    fun_prop
  have hz : ∃ᶠ y in 𝓝[≠] x, f y = 0 := by
    refine hs.mono fun y hy => ?_
    unfold f
    rw [← he]
    exact hker (Submodule.subset_span (mem_image_of_mem _ hy))
  have hc : c = 0 := independent hp (fun y =>
    ha.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0)
      analyticOnNhd_const isPreconnected_univ (mem_univ x) hz (mem_univ y))
  apply hL
  ext z
  simp only [he, hc, Pi.zero_apply, mul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

omit [Fintype J] in
/-- Exact scalar form for any finite set of derivatives. A common
open region works for the whole family and the offsets can differ
in every coordinate. -/
theorem laplace [Finite I] [Finite J] {S : Set ℝ} {x : ℝ} (hs : ∃ᶠ y in 𝓝[≠] x, y ∈ S)
    (hp : Function.Injective fun i => (t i, p i))
    (ν : I → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] (l : I → ℝ)
    (hS : ∀ i, S ⊆ (ν i).support) (hl : ∀ i, l i ∉ S) :
    ∃ U : Set (J → ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ v : I → J → ℝ, (∀ i, v i ∈ U) → ∀ z : I → J → ℝ, ∀ᶠ c : ℝ in atTop,
        ∃ f : I → ℝ → ℝ, (∀ i, Bump (l i) (f i)) ∧
          ∀ i j, (∫ y, f i y * probe t p y j ∂ν i) = c * v i j + z i j := by
  let := Fintype.ofFinite J
  have hc := continuous_probe t p
  obtain ⟨U, hu, hn, he⟩ := interpolation hc (span hs hp) ν l hS hl
  refine ⟨U, hu, hn, fun v hv z => ?_⟩
  filter_upwards [he v hv z] with c hh
  obtain ⟨f, hf, hz⟩ := hh
  refine ⟨f, hf, fun i j => ?_⟩
  have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).integral_comp_comm
    ((hf i).integrable hc (ν i))
  rw [hz] at he
  exact he

end Rati.SLT.Phase.Interpolation
