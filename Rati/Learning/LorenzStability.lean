/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PowerLorenz
import Rati.Learning.RetentionDistance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Stability of optimal record selection

For a strictly convex limiting Lorenz curve a rule achieves the
lower bound iff it agrees in weighted mean with the low-score rule.
The target share may vary, even towards either endpoint.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g Z U : ι → Ω → ℝ} {p q a b ε : ℝ}
variable {B : ι → ℝ}

/-- Near equality in the midpoint inequality, with a moving approximate midpoint. -/
private theorem close_of_midpoint {k : ℝ} (hk : 1 < k) (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |x + y - 2 * b| ≤ δ → x ^ k + y ^ k ≤ 2 * b ^ k + δ → |x - y| < ε := by
  let C := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    {z : ℝ × ℝ × ℝ | ε ≤ |z.1 - z.2.1|}
  have hc : IsCompact C := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le continuous_const (by fun_prop))
  by_cases hn : C.Nonempty
  · let φ (z : ℝ × ℝ × ℝ) := max |z.1 + z.2.1 - 2 * z.2.2|
      (z.1 ^ k + z.2.1 ^ k - 2 * z.2.2 ^ k)
    have hφ : Continuous φ := by
      have hk' : 0 ≤ k := zero_le_one.trans hk.le
      unfold φ
      fun_prop (disch := exact Or.inr hk')
    obtain ⟨⟨x, y, b⟩, ⟨⟨hx, hy, _⟩, hxy⟩, hm⟩ := hc.exists_isMinOn hn hφ.continuousOn
    have hp : 0 < φ (x, y, b) := by
      by_contra! hl
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp hl
      have hb : x + y - 2 * b = 0 := abs_nonpos_iff.mp h₁
      have hnxy : x ≠ y := sub_ne_zero.mp (abs_pos.mp (he.trans_le hxy))
      have hh : (0 : ℝ) < 1 / 2 := by norm_num
      have hj := (strictConvexOn_rpow hk).2 (show x ∈ Ici 0 from hx.1)
        (show y ∈ Ici 0 from hy.1) hnxy hh hh (by norm_num)
      simp only [smul_eq_mul, show 1 / 2 * x + 1 / 2 * y = b by linarith only [hb]] at hj
      change x ^ k + y ^ k - 2 * b ^ k ≤ 0 at h₂
      linarith only [hj, h₂]
    refine ⟨_, half_pos hp, fun u hu v hv w hw hs ht => ?_⟩
    by_contra! hne
    have hle := hm (show (u, v, w) ∈ C from ⟨⟨hu, hv, hw⟩, hne⟩)
    exact (not_le.mpr (half_lt_self hp)) (hle.trans (max_le hs (by
      change u ^ k + v ^ k - 2 * w ^ k ≤ _
      linarith only [ht])))
  exact ⟨1, zero_lt_one, fun x hx y hy b hb _ _ =>
    lt_of_not_ge fun h => hn ⟨(x, y, b), ⟨hx, hy, hb⟩, h⟩⟩

namespace PowerLorenz

variable (h : PowerLorenz P L f g Z p q)
include h

theorem threshold (hb : ∀ᶠ i in L, B i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => weightedMean P (belowScore (Z i) (B i ^ p⁻¹)) (f i) - B i) L (𝓝 0) ∧
    Tendsto (fun i => weightedMean P (belowScore (Z i) (B i ^ p⁻¹)) (g i) - B i ^ (q / p))
      L (𝓝 0) := by
  have hh (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in L,
        |weightedMean P (belowScore (Z i) (B i ^ p⁻¹)) (f i) - B i| < ε ∧
        |weightedMean P (belowScore (Z i) (B i ^ p⁻¹)) (g i) - B i ^ (q / p)| < ε := by
    filter_upwards [hb, h.order, h.threshold_uniform he] with i hi ho ht
    have hm := measurableSet_le ho.measurable (measurable_const (a := B i ^ p⁻¹))
    simpa only [scoreShare, massShare_eq P _ hm, belowScore] using ht (B i) hi
  simp only [Metric.tendsto_nhds, Real.dist_eq, sub_zero]
  exact ⟨fun ε he => (hh ε he).mono fun _ h => h.1, fun ε he => (hh ε he).mono fun _ h => h.2⟩

/-- The two sampling laws assign vanishing share to exactly the same rules. -/
theorem small_iff (hu : ∀ᶠ i in L, Retention (U i)) :
    Tendsto (fun i => weightedMean P (U i) (f i)) L (𝓝 0) ↔
      Tendsto (fun i => weightedMean P (U i) (g i)) L (𝓝 0) := by
  have hk := div_pos h.second.pos h.first.pos
  constructor
  · intro ht
    have hh := ((ht.const_sub 1).rpow_const (p := q / p) (Or.inr hk.le)).const_sub 1
    rw [sub_zero, Real.one_rpow, sub_self] at hh
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h.bounds (half_pos he), h.order, hu, hh.eventually (gt_mem_nhds (half_pos he))]
      with i hi ho hv hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ho.second.mem hv).1]
    linarith only [(hi _ hv).2, hb]
  intro ht
  have hh : Tendsto (fun i => weightedMean P (U i) (f i) ^ (q / p)) L (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h.lower (half_pos he), h.order, hu, ht.eventually (gt_mem_nhds (half_pos he))]
      with i hi ho hv hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (ho.first.mem hv).1 _)]
    linarith only [hi _ hv, hb]
  have hi := hh.rpow_const (p := (q / p)⁻¹) (Or.inr (inv_pos.mpr hk).le)
  rw [Real.zero_rpow (inv_pos.mpr hk).ne'] at hi
  refine hi.congr' ?_
  filter_upwards [h.order, hu] with i ho hv
  exact Real.rpow_rpow_inv (ho.first.mem hv).1 hk.ne'

theorem agree {V : ι → Ω → ℝ} (hpq : p < q) (hb : ∀ᶠ i in L, B i ∈ Icc (0 : ℝ) 1)
    (hu : ∀ᶠ i in L, Retention (U i)) (hv : ∀ᶠ i in L, Retention (V i))
    (h₁ : Tendsto (fun i => weightedMean P (U i) (f i) - B i) L (𝓝 0))
    (h₂ : Tendsto (fun i => weightedMean P (V i) (f i) - B i) L (𝓝 0))
    (h₃ : Tendsto (fun i => weightedMean P (U i) (g i) - B i ^ (q / p)) L (𝓝 0))
    (h₄ : Tendsto (fun i => weightedMean P (V i) (g i) - B i ^ (q / p)) L (𝓝 0)) :
    Tendsto (fun i => weightedMean P (fun ω => |U i ω - V i ω|) (f i)) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hm⟩ := close_of_midpoint ((one_lt_div h.first.pos).mpr hpq) he
  have h₅ := h₁.add h₂
  have h₆ := h₃.add h₄
  rw [zero_add] at h₅ h₆
  filter_upwards [hb, hu, hv, h.order, h.lower (half_pos (half_pos hd)),
    Metric.tendsto_nhds.mp h₅ _ hd, h₆.eventually (gt_mem_nhds (half_pos hd))]
    with i hi hu' hv' ho hl hs ht
  rw [Real.dist_eq, sub_zero] at hs ⊢
  rw [← ho.first.lattice_sub hu' hv']
  refine hm _ (ho.first.mem (hu'.upper hv')) _ (ho.first.mem (hu'.lower hv')) _ hi ?_ ?_
  · rw [ho.first.lattice_add hu' hv', two_mul, add_sub_add_comm]
    exact hs.le
  linarith only [hl _ (hu'.upper hv'), hl _ (hu'.lower hv'), ho.second.lattice_add hu' hv', ht]

/-- The entire pair of performance targets is equivalent to agreement with the cutoff. -/
theorem optimal_iff (hpq : p < q) (hb : ∀ᶠ i in L, B i ∈ Icc (0 : ℝ) 1)
    (hu : ∀ᶠ i in L, Retention (U i)) :
    (Tendsto (fun i => weightedMean P (U i) (f i) - B i) L (𝓝 0) ∧
     Tendsto (fun i => weightedMean P (U i) (g i) - B i ^ (q / p)) L (𝓝 0)) ↔
    Tendsto (fun i => weightedMean P (fun ω => |U i ω - belowScore (Z i) (B i ^ p⁻¹) ω|)
      (f i)) L (𝓝 0) := by
  have hv : ∀ᶠ i in L, Retention (belowScore (Z i) (B i ^ p⁻¹)) :=
    h.order.mono fun _ ho => Retention.below ho.measurable _
  obtain ⟨hf, hg⟩ := h.threshold hb
  refine ⟨fun hh => h.agree hpq hb hu hv hh.1 hf hh.2 hg, fun hd => ?_⟩
  have hh := (h.small_iff ((hu.and hv).mono fun _ hi => hi.1.diff hi.2)).mp hd
  exact ⟨SamplingWeight.tendsto_of_distance (h.order.mono fun _ ho => ho.first) hu hv hd hf,
    SamplingWeight.tendsto_of_distance (h.order.mono fun _ ho => ho.second) hu hv hh hg⟩

/-- A common score cutoff can be used across any number of pairs. -/
theorem transfer {r : ℝ} {g' : ι → Ω → ℝ}
    (h' : PowerLorenz P L f g' Z p r ∨ PowerLorenz P L g' f Z r p)
    (hpq : p < q) (hb : ∀ᶠ i in L, B i ∈ Icc (0 : ℝ) 1)
    (hu : ∀ᶠ i in L, Retention (U i))
    (hf : Tendsto (fun i => weightedMean P (U i) (f i) - B i) L (𝓝 0))
    (hg : Tendsto (fun i => weightedMean P (U i) (g i) - B i ^ (q / p)) L (𝓝 0)) :
    Tendsto (fun i => weightedMean P (U i) (g' i) - B i ^ (r / p)) L (𝓝 0) := by
  let V := fun i => belowScore (Z i) (B i ^ p⁻¹)
  have hv : ∀ᶠ i in L, Retention (V i) := h.order.mono fun _ ho => Retention.below ho.measurable _
  have hd := (h.optimal_iff hpq hb hu).mp ⟨hf, hg⟩
  have hw := (hu.and hv).mono fun _ hi => hi.1.diff hi.2
  rcases h' with h' | h'
  · exact SamplingWeight.tendsto_of_distance (h'.order.mono fun _ ho => ho.second) hu hv
      ((h'.small_iff hw).mp hd) (h'.threshold hb).2
  refine SamplingWeight.tendsto_of_distance (h'.order.mono fun _ ho => ho.first) hu hv
    ((h'.small_iff hw).mpr hd) ?_
  have hr := h'.first.pos
  have hp := h.first.pos
  have hb' : ∀ᶠ i in L, B i ^ (r / p) ∈ Icc (0 : ℝ) 1 := hb.mono fun _ hi =>
    ⟨Real.rpow_nonneg hi.1 _, Real.rpow_le_one hi.1 hi.2 (div_pos hr hp).le⟩
  refine (h'.threshold hb').1.congr' ?_
  filter_upwards [hb] with i hi
  dsimp only [V]
  rw [← Real.rpow_mul hi.1, show r / p * r⁻¹ = p⁻¹ by field_simp]

end PowerLorenz
end Rati.Learning
