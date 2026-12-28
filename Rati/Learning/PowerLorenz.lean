/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OrderedReports
import Rati.Learning.PowerCDF

/-! # Lorenz bounds from two score distributions

Order records by an observable score Z. Suppose the density ratio of
the second sampling weight against the first increases with Z, and the
two score distributions tend to powers p and q on the unit interval.
At first share b, the smallest possible second share tends to b^(q/p).
The bound holds uniformly over measurable randomized rules.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g Z U : ι → Ω → ℝ} {p q a b ε : ℝ}

def scoreShare (P : Measure Ω) (f Z : ι → Ω → ℝ) (i : ι) (x : ℝ) :=
  massShare P (f i) {ω | Z i ω ≤ x}

structure PowerLorenz (P : Measure Ω) (L : Filter ι) (f g Z : ι → Ω → ℝ) (p q : ℝ) : Prop where
  order : ∀ᶠ i in L, OrderedReports P (f i) (g i) (Z i)
  first : PowerCDF L (scoreShare P f Z) p
  second : PowerCDF L (scoreShare P g Z) q

namespace PowerLorenz

variable (h : PowerLorenz P L f g Z p q)
include h

theorem threshold_uniform (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ b ∈ Icc (0 : ℝ) 1,
      |scoreShare P f Z i (b ^ p⁻¹) - b| < ε ∧
      |scoreShare P g Z i (b ^ p⁻¹) - b ^ (q / p)| < ε := by
  have hp := h.first.pos
  filter_upwards [Metric.tendstoUniformly_iff.mp h.first.uniform ε hε,
    Metric.tendstoUniformly_iff.mp h.second.uniform ε hε] with i hi hj b hb
  have hx : b ^ p⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hb.1 _, Real.rpow_le_one hb.1 hb.2 (by positivity)⟩
  have hh := And.intro (hi (b ^ p⁻¹)) (hj (b ^ p⁻¹))
  simp only [Real.dist_eq, powerCDF, clipUnit_eq hx, Real.rpow_inv_rpow hb.1 hp.ne',
    ← Real.rpow_mul hb.1, ← div_eq_inv_mul] at hh
  rwa [abs_sub_comm, abs_sub_comm (scoreShare P g Z i _)]

theorem lower (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ u : Ω → ℝ, Retention u →
      weightedMean P u (f i) ^ (q / p) ≤ weightedMean P u (g i) + ε := by
  have hk := div_pos h.second.pos h.first.pos
  have hc : ContinuousOn (fun b : ℝ => b ^ (q / p)) (Icc 0 1) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr hk.le)
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ (half_pos hε)
  filter_upwards [h.threshold_uniform (lt_min (half_pos hε) (half_pos hd)), h.order]
    with i hi ho u hU
  let b := weightedMean P u (f i)
  have hb : b ∈ Icc (0 : ℝ) 1 := ho.first.mem hU
  let a := max 0 (b - δ / 2)
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _,
    (max_le hb.1 (sub_le_self _ (half_pos hd).le)).trans hb.2⟩
  have hh : |b ^ (q / p) - a ^ (q / p)| < ε / 2 := by
    rw [← Real.dist_eq]
    refine hu b hb a ha ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (show a ≤ b from max_le hb.1 (sub_le_self _ (half_pos hd).le)))]
    exact sub_lt_iff_lt_add.mpr (by linarith only [hd,
      show b - δ / 2 ≤ a from le_max_right _ _])
  have hj : a ^ (q / p) ≤ weightedMean P u (g i) + ε / 2 := by
    rcases ha.1.eq_or_lt with he | hp
    · rw [← he, Real.zero_rpow hk.ne']
      exact add_nonneg (ho.second.mem hU).1 (half_pos hε).le
    obtain ⟨h₁, h₂⟩ := hi a ha
    have h₃ : scoreShare P f Z i (a ^ p⁻¹) < b := by
      have he : a = b - δ / 2 := max_eq_right
        (le_of_lt ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)))
      linarith only [(abs_lt.mp h₁).2, min_le_right (ε / 2) (δ / 2), he]
    have h₄ : scoreShare P g Z i (a ^ p⁻¹) ≤ weightedMean P u (g i) :=
      ho.compare hU _ h₃
    linarith only [(abs_lt.mp h₂).1, h₄, min_le_left (ε / 2) (δ / 2)]
  change b ^ (q / p) ≤ _
  linarith only [hj, (abs_lt.mp hh).2]

theorem bounds (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ u : Ω → ℝ, Retention u →
      let b := weightedMean P u (f i)
      let a := weightedMean P u (g i)
      b ^ (q / p) - ε ≤ a ∧ a ≤ 1 - (1 - b) ^ (q / p) + ε := by
  filter_upwards [h.lower hε, h.order] with i hi ho u hu
  have hh := hi _ hu.compl
  rw [ho.first.compl hu, ho.second.compl hu] at hh
  exact ⟨by linarith only [hi u hu], by linarith only [hh]⟩

end PowerLorenz
end Rati.Learning
