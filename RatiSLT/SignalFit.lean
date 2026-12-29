/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalSeparation

/-! # A constrained maximum likelihood signal

No stochastic assumption is made on the observed signs. An optimum
can occur at a boundary with a nonzero score, or be nonunique when
every multiplier vanishes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w z R r : ℝ}

/-- First order optimality on the feasible interval. -/
structure SignalFit (d : ι → ℝ) (a : ι → Bool) (R z : ℝ) : Prop where
  mem : |z| ≤ R
  left : -R < z → 0 ≤ score d z a
  right : z < R → score d z a ≤ 0

theorem exists_signalFit (d : ι → ℝ) (a : ι → Bool) (hR : 0 ≤ R) :
    ∃ z, SignalFit d a R z := by
  by_cases hl : score d (-R) a ≤ 0
  · exact ⟨-R, by rw [abs_neg, abs_of_nonneg hR], fun h => (lt_irrefl _ h).elim, fun _ => hl⟩
  by_cases hr : 0 ≤ score d R a
  · exact ⟨R, (abs_of_nonneg hR).le, fun _ => hr, fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' (neg_le_self hR) (continuous_score d a).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_not_ge hr, le_of_not_ge hl⟩)
  exact ⟨z, abs_le.mpr hz, fun _ => he.ge, fun _ => he.le⟩

def empiricalFit (d : ι → ℝ) (a : ι → Bool) (R : ℝ) :=
  (exists_signalFit d a (abs_nonneg R)).choose

theorem empiricalFit_spec (d : ι → ℝ) (a : ι → Bool) (hR : 0 ≤ R) :
    SignalFit d a R (empiricalFit d a R) := by
  have h := (exists_signalFit d a (abs_nonneg R)).choose_spec
  change SignalFit d a |R| (empiricalFit d a R) at h
  rwa [abs_of_nonneg hR] at h

namespace SignalFit
variable (h : SignalFit d a R z) (hd : ∀ i, |d i| ≤ 1) (hR : R ≤ 1)
include h hd hR

/-- Compare a candidate with any intervening signal. -/
theorem separation (hv : |v| ≤ R) (ho : v ≤ w ∧ w ≤ z ∨ z ≤ w ∧ w ≤ v)
    (hr : 0 ≤ r) (hg : r ≤ |v - w|) :
    likelihood d a v ≤ Real.exp (-(curvature * r ^ 2 * strength d)) * likelihood d a w := by
  have hw : |w| ≤ R := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hv
    obtain ⟨h₃, h₄⟩ := abs_le.mp h.mem
    exact abs_le.mpr (ho.elim (fun h => ⟨h₁.trans h.1, h.2.trans h₄⟩)
      (fun h => ⟨h₃.trans h.1, h.2.trans h₂⟩))
  have hb : score d w a * (v - w) ≤ 0 := by
    by_cases hvw : v = w
    · simp [hvw]
    rcases ho with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mul_nonpos_of_nonneg_of_nonpos
        ((h.left (((abs_le.mp hv).1.trans_lt (h₁.lt_of_ne hvw)).trans_le h₂)).trans
          (score_antitone hd a (hw.trans hR) (h.mem.trans hR) h₂)) (sub_nonpos.mpr h₁)
    exact mul_nonpos_of_nonpos_of_nonneg
      ((score_antitone hd a (h.mem.trans hR) (hw.trans hR) h₁).trans
        (h.right (h₁.trans_lt ((h₂.lt_of_ne (Ne.symm hvw)).trans_le (abs_le.mp hv).2))))
      (sub_nonneg.mpr h₂)
  have hs := pow_le_pow_left₀ hr hg 2
  rw [sq_abs] at hs
  have ht := (mul_le_mul_of_nonneg_left hs
    (mul_nonneg curvature_pos.le (strength_nonneg d))).trans
    (divergence_bounds hd (hw.trans hR) (hv.trans hR)).1
  rw [← div_le_iff₀ (likelihood_pos d a w), likelihood_ratio, Real.exp_le_exp]
  linarith only [hb, ht]

theorem maximum (hv : |v| ≤ R) : likelihood d a v ≤ likelihood d a z := by
  have ho : v ≤ z ∧ z ≤ z ∨ z ≤ z ∧ z ≤ v := (le_total v z).imp
    (fun h => ⟨h, le_rfl⟩) (fun h => ⟨le_rfl, h⟩)
  simpa using h.separation hd hR hv ho le_rfl (abs_nonneg (v - z))

theorem score_control (hu : |u| ≤ 1) (hv : |v| ≤ R)
    (hl : -R < v → v ≤ u) (hr : v < R → u ≤ v) :
    2 * curvature * strength d * |z - v| ≤ |score d u a| := by
  rcases lt_trichotomy z v with he | he | he
  · have hs := score_decrease hd (h.mem.trans hR) (hv.trans hR) a
    have hb := (h.right (he.trans_le (abs_le.mp hv).2))
    have ha := score_antitone hd a (hv.trans hR) hu (hl ((abs_le.mp h.mem).1.trans_lt he))
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr he)]
    rw [sq, ← mul_assoc] at hs
    exact (le_of_mul_le_mul_right hs (sub_pos.mpr he)).trans
      (by linarith only [hb, ha, neg_le_abs (score d u a)])
  · rw [he, sub_self, abs_zero, mul_zero]
    exact abs_nonneg _
  have hs := score_decrease hd (hv.trans hR) (h.mem.trans hR) a
  have hb := h.left ((abs_le.mp hv).1.trans_lt he)
  have ha := score_antitone hd a hu (hv.trans hR) (hr (he.trans_le (abs_le.mp h.mem).2))
  rw [abs_of_pos (sub_pos.mpr he)]
  rw [sq, ← mul_assoc] at hs
  exact (le_of_mul_le_mul_right hs (sub_pos.mpr he)).trans
    (by linarith only [hb, ha, le_abs_self (score d u a)])

end SignalFit
end Rati.SLT.DiscountProbe
