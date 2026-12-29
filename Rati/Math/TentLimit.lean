/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Math.TentCurves
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Limits of concave profiles under a common tent

The two arms bound all secant slopes, including secants ending
at the boundary. This upgrades pointwise convergence to uniform
convergence on the full interval.
-/

public section
noncomputable section
namespace Rati.Math.Tent
open Filter Set
open scoped Topology

variable {r x y : ℝ} {f g : ℝ → ℝ}

theorem Profile.left_end (h : Profile r f) (hr : 0 ≤ r) : f 0 = 0 := by
  have hb := h.bounds 0 (left_mem_Icc.mpr hr)
  exact (hb.2.trans (min_le_left _ _)).antisymm hb.1

theorem Profile.secant_upper (h : Profile r f) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ r) :
    f y - f x ≤ y - x := by
  rcases hxy.eq_or_lt with rfl | hl
  · simp
  have hc := h.chord (le_refl 0) hx hxy hy
  rw [h.left_end (hx.trans (hxy.trans hy))] at hc
  have hb := (h.bounds y ⟨hx.trans hxy, hy⟩).2.trans (min_le_left _ _)
  apply le_of_mul_le_mul_left _ (hx.trans_lt hl)
  linarith only [hc, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy)]

theorem Profile.dist_le (h : Profile r f) (hx : x ∈ Icc 0 r) (hy : y ∈ Icc 0 r) :
    dist (f x) (f y) ≤ dist x y := by
  wlog he : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this hy hx (le_of_not_ge he)
  have hl := h.flip.secant_upper (mirror hy).1 (sub_le_sub_left he r) (mirror hx).2
  simp only [reflect, sub_sub_cancel] at hl
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr he), abs_le]
  constructor <;> linarith only [hl, h.secant_upper hx.1 he hy.2]

theorem Profile.continuousOn (h : Profile r f) : ContinuousOn f (Icc 0 r) :=
  Metric.continuousOn_iff.mpr fun _ hx ε hε =>
    ⟨ε, hε, fun _ hy hd => (h.dist_le hy hx).trans_lt hd⟩

variable {ι : Type*} {L : Filter ι} [L.NeBot] {F : ι → ℝ → ℝ}

theorem Profile.of_tendsto (h : ∀ i, Profile r (F i))
    (ht : ∀ x ∈ Icc 0 r, Tendsto (fun i => F i x) L (𝓝 (f x))) :
    Profile r f := by
  constructor
  · intro x hx
    exact isClosed_Icc.mem_of_tendsto (ht x hx) (Eventually.of_forall fun i => (h i).bounds x hx)
  intro x t z hx hxt htz hz
  have hy := hxt.trans htz
  exact le_of_tendsto_of_tendsto
    (((ht x ⟨hx, hy.trans hz⟩).const_mul _).add ((ht z ⟨hx.trans hy, hz⟩).const_mul _))
    ((ht t ⟨hx.trans hxt, htz.trans hz⟩).const_mul _)
    (Eventually.of_forall fun i => (h i).chord hx hxt htz hz)

theorem Profile.uniform_limit (h : ∀ i, Profile r (F i))
    (ht : ∀ x ∈ Icc 0 r, Tendsto (fun i => F i x) L (𝓝 (f x))) :
    TendstoUniformlyOn F f L (Icc 0 r) := by
  have hf := Profile.of_tendsto h ht
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hp : 0 < ε / 3 := by linarith
  refine ⟨Metric.ball x (ε / 3) ∩ Icc 0 r, inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hp)) self_mem_nhdsWithin, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ht x hx) _ hp] with i hi y hy
  have hd := Metric.mem_ball.mp hy.1
  have hl := (hf.dist_le hy.2 hx).trans_lt hd
  have hr := ((h i).dist_le hy.2 hx).trans_lt hd
  linarith only [hl, hi, hr, dist_triangle (f y) (f x) (F i y),
    dist_triangle (F i y) (F i x) (f x), dist_comm (f x) (F i y)]


/-- Maximum excess of the first profile over the second. -/
def maxGap (r : ℝ) (f g : ℝ → ℝ) :=
  sSup ((fun t => f t - g t) '' Icc 0 r)

theorem Profile.maxGap_attained (hf : Profile r f) (hg : Profile r g) (hr : 0 ≤ r) :
    ∃ t ∈ Icc 0 r, f t - g t = maxGap r f g := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr)
    (hf.continuousOn.sub hg.continuousOn)
  have h : IsGreatest ((fun s => f s - g s) '' Icc 0 r) (f t - g t) := by
    refine ⟨mem_image_of_mem _ ht, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hm hs
  exact ⟨t, ht, h.csSup_eq.symm⟩

theorem Profile.le_maxGap (hf : Profile r f) (hg : Profile r g) (hx : x ∈ Icc 0 r) :
    f x - g x ≤ maxGap r f g :=
  le_csSup (isCompact_Icc.bddAbove_image (hf.continuousOn.sub hg.continuousOn))
    (mem_image_of_mem (fun s => f s - g s) hx)

theorem Profile.maxGap_nonneg (hf : Profile r f) (hg : Profile r g) (hr : 0 ≤ r) :
    0 ≤ maxGap r f g := by
  simpa only [hf.left_end hr, hg.left_end hr, sub_self] using
    hf.le_maxGap hg (left_mem_Icc.mpr hr)

theorem Profile.maxGap_zero_iff (hf : Profile r f) (hg : Profile r g) (hr : 0 ≤ r) :
    maxGap r f g = 0 ↔ ∀ t ∈ Icc 0 r, f t ≤ g t := by
  refine ⟨fun he t ht => sub_nonpos.mp ((hf.le_maxGap hg ht).trans_eq he), fun h => ?_⟩
  obtain ⟨t, ht, he⟩ := hf.maxGap_attained hg hr
  exact le_antisymm (he.symm.trans_le (sub_nonpos.mpr (h t ht))) (hf.maxGap_nonneg hg hr)

theorem Profile.tendsto_maxGap {G : ι → ℝ → ℝ} (hr : 0 ≤ r)
    (hF : ∀ i, Profile r (F i)) (hG : ∀ i, Profile r (G i))
    (hf : ∀ x ∈ Icc 0 r, Tendsto (fun i => F i x) L (𝓝 (f x)))
    (hg : ∀ x ∈ Icc 0 r, Tendsto (fun i => G i x) L (𝓝 (g x))) :
    Tendsto (fun i => maxGap r (F i) (G i)) L (𝓝 (maxGap r f g)) := by
  have ha := Profile.of_tendsto hF hf
  have hb := Profile.of_tendsto hG hg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (Profile.uniform_limit hF hf) _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (Profile.uniform_limit hG hg) _ (half_pos hε)] with i h₁ h₂
  have hl (x : ℝ) (hx : x ∈ Icc 0 r) : |f x - F i x| < ε / 2 := by
    simpa only [Real.dist_eq] using h₁ x hx
  have hu (x : ℝ) (hx : x ∈ Icc 0 r) : |g x - G i x| < ε / 2 := by
    simpa only [Real.dist_eq] using h₂ x hx
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨t, ht, he⟩ := ha.maxGap_attained hb hr
    linarith only [he, (hF i).le_maxGap (hG i) ht, (abs_lt.mp (hl t ht)).2, (abs_lt.mp (hu t ht)).1]
  obtain ⟨t, ht, he⟩ := (hF i).maxGap_attained (hG i) hr
  linarith only [he, ha.le_maxGap hb ht, (abs_lt.mp (hl t ht)).1, (abs_lt.mp (hu t ht)).2]

end Rati.Math.Tent
