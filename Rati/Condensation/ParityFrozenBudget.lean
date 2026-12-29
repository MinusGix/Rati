/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenDistance
import Rati.Condensation.ParityFrozenSimulation
import Rati.Learning.MixtureBudget

/-!
# Necessary sample budgets for a whole simulated stream

Varying the noise is exactly a mixture of the two gate rows.
This puts the simulation question under the general budget
comparison for independent samples.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Channel.MixtureBudget

/-- The midpoint alone determines the ratio of the two
one-record discriminations. -/
def ratio (t : ℝ) := scale t / (slope * (1 - t ^ 2))

theorem denom_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : 0 < slope * (1 - t ^ 2) :=
  mul_pos (by linarith only [slope_box.1]) (by nlinarith only [ht.1, ht.2])

theorem ratio_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : 0 < ratio t :=
  div_pos (lt_trans (by linarith only [slope_box.1]) (scale_box ht).1) (denom_pos t ht)

theorem ratio_continuous : ContinuousOn ratio (Icc (0 : ℝ) (1 / 2)) := by
  have ha : Continuous scale := by unfold scale secondMass; fun_prop
  have hb : Continuous (fun t : ℝ => slope * (1 - t ^ 2)) := by fun_prop
  exact ha.continuousOn.div hb.continuousOn fun t ht => (denom_pos t ht).ne'

theorem around {t : ℝ} (h : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ x y, center x y = t ∧ x ≠ y := by
  let r := min t (1 / 2 - t) / 2
  have hr : 0 < r := half_pos (lt_min h.1 (sub_pos.mpr h.2))
  have hl : r < t := by
    have : 2*r ≤ t := by unfold r; linarith [min_le_left t (1/2-t)]
    linarith
  have hu : t + r < 1/2 := by
    have : 2*r ≤ 1/2-t := by unfold r; linarith [min_le_right t (1/2-t)]
    linarith
  let x : Noise := ⟨t+r, by linarith, hu⟩
  let y : Noise := ⟨t-r, sub_pos.mpr hl, by linarith only [hu, hr]⟩
  refine ⟨x, y, by unfold center; dsimp [x,y]; ring, ?_⟩
  intro he
  have hh : t+r = t-r := congrArg Noise.p he
  linarith

/-- A useful comparison away from the endpoint. -/
theorem ratio_inner : 938 < ratio 0.47 := by
  rw [ratio, lt_div_iff₀ (denom_pos _ (by constructor <;> norm_num))]
  have hb : secondMass 0.47 ∈ Icc (0.137299 : ℝ) 0.137300 := by
    unfold secondMass
    constructor <;> linarith only [r_box.1, r_box.2, keep_box.1, keep_box.2]
  have hu : (1.73596:ℝ) ≤ 2 - star.q - secondMass 0.47 := by
    linarith only [hb.2, q_box.2]
  unfold scale
  linarith only [slope_box.2, mul_le_mul hb.1 hu (by norm_num)
    (show 0 ≤ secondMass 0.47 by linarith only [hb.1])]

theorem scale_end :
    scale (1 / 2) ∈ Icc (2 * (0.13785902 * 1.73540396) : ℝ) (2 * (0.13785904 * 1.73540399)) ∧
    scale 0 ∈ Icc (2 * (0.12853206 * 1.74473091) : ℝ) (2 * (0.12853209 * 1.74473095)) := by
  have h (t a b c e : ℝ) (hb : secondMass t ∈ Icc a b)
      (hd : 2 - star.q - secondMass t ∈ Icc c e) (ha : 0 ≤ a) (hc : 0 ≤ c) :
      scale t ∈ Icc (2 * (a*c)) (2 * (b*e)) := by
    unfold scale
    rw [mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul hb.1 hd.1 hc (ha.trans hb.1)) (by norm_num),
      mul_le_mul_of_nonneg_left
        (mul_le_mul hb.2 hd.2 (hc.trans hd.1) (ha.trans (hb.1.trans hb.2))) (by norm_num)⟩
  have he := h (1 / 2) 0.13785902 0.13785904 1.73540396 1.73540399
    (by unfold secondMass; constructor <;> linarith only [r_box.1, r_box.2, keep_box.1, keep_box.2])
    (by unfold secondMass; constructor <;>
      linarith only [r_box.1, r_box.2, keep_box.1, keep_box.2, q_box.1, q_box.2])
    (by norm_num) (by norm_num)
  have hz := h 0 0.12853206 0.12853209 1.74473091 1.74473095
    (by unfold secondMass; constructor <;> linarith only [r_box.1, r_box.2, keep_box.1, keep_box.2])
    (by unfold secondMass; constructor <;>
      linarith only [r_box.1, r_box.2, keep_box.1, keep_box.2, q_box.1, q_box.2])
    (by norm_num) (by norm_num)
  exact ⟨he, hz⟩

/-- The limiting obstruction is stronger than 978 to one. -/
theorem ratio_end :
    ratio (1 / 2) ∈ Ioo (978.73 : ℝ) 978.75 ∧ ratio 0 ∈ Ioo (688.06 : ℝ) 688.08 := by
  obtain ⟨he, hz⟩ := scale_end
  constructor
  · have hp := denom_pos (1 / 2) (by constructor <;> norm_num)
    rw [mem_Ioo, ratio, lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith only [he.1, he.2, slope_box.1, slope_box.2]
  have hp := denom_pos 0 (by constructor <;> norm_num)
  rw [mem_Ioo, ratio, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [hz.1, hz.2, slope_box.1, slope_box.2]

namespace Device

variable (D : Device)

theorem affine : JointlyAffine D.flags D.gates := by
  rw [← D.simulate]
  intro x y t ht
  let a := (1-t)*x.p + t*y.p
  have ht' := sub_nonneg.mpr ht.2
  have hp : 0 < a := by
    unfold a
    rcases ht.1.eq_or_lt with e|h
    · simpa [← e] using x.pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht' x.pos.le) (mul_pos h y.pos)
  have hl : a < 1 / 2 := by
    unfold a
    rcases ht.1.eq_or_lt with e|h
    · simpa [← e] using x.small
    linarith only [mul_le_mul_of_nonneg_left x.small.le ht', mul_lt_mul_of_pos_left y.small h]
  let z : Noise := ⟨a, hp, hl⟩
  have hh (b) : D.gates z b = (1-t)*D.gates x b + t*D.gates y b := by
    cases b <;> simp [gates, D.gate_yes, D.gate_no, z, a] <;> ring
  refine ⟨z, ?_, hh⟩
  intro i
  simp only [Channel.comp_apply, hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem flag_pos {x y : Noise} (h : x ≠ y) :
    0 < (D.flags x).triangular (D.flags y) := by
  change 0 < (D.flagLaw x).triangular (D.flagLaw y)
  rw [D.flag_distance]
  have hr : radius x y ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Noise.p_injective.ne h)) (by norm_num)
  have hp : 0 < slope := by linarith only [slope_box.1]
  exact div_pos (by positivity) (scale_pos x y)

theorem ratio_eq (x y : Noise) :
    (D.gates x).triangular (D.gates y) =
      ratio (center x y) * (D.flags x).triangular (D.flags y) := by
  change (D.gateLaw x).triangular (D.gateLaw y) =
    _ * (D.flagLaw x).triangular (D.flagLaw y)
  rw [D.gate_distance, D.flag_distance, ratio]
  have h := scale_pos x y
  have hl := center_pos x y
  have hp : 0 < slope := by linarith only [slope_box.1]
  field_simp

theorem fraction {x y : Noise} (hne : x ≠ y) {m n : ℕ} {ε δ : ℝ}
    (h : (D.flags.iid m).Simulates (D.gates.iid n) ε)
    (hd : δ ∈ Ioo (0 : ℝ) 1) (he : 4 * ε ≤ δ ^ 2)
    (hb : 2 * δ ≤ (1 - δ) * (n * (D.gates x).triangular (D.gates y))) :
    (1 - δ) ^ 2 * ratio (center x y) * n ≤ m := by
  have hh := D.affine.comparison h hd he x y hb
  rw [D.ratio_eq] at hh
  apply le_of_mul_le_mul_right _ (D.flag_pos hne)
  linarith only [hh]

/-- A numerical obstruction for a joint output, already at
one-percent error on a stream of two hundred and fifty gates. -/
theorem six_hundred {m n : ℕ} (hn : 250 ≤ n)
    (h : (D.flags.iid m).Simulates (D.gates.iid n) 0.01) :
    600 * n < m := by
  let x : Noise := ⟨0.498, by norm_num, by norm_num⟩
  let y : Noise := ⟨0.442, by norm_num, by norm_num⟩
  have hne : x ≠ y := fun e => by
    have hh := congrArg Noise.p e
    norm_num [x, y] at hh
  have hc : center x y = 0.47 := by norm_num [center, x, y]
  have ha : (250:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 2 * (0.2:ℝ) ≤ (1 - 0.2) * (n * (D.gates x).triangular (D.gates y)) := by
    change _ ≤ _ * (_ * (D.gateLaw x).triangular (D.gateLaw y))
    rw [D.gate_distance, hc, show radius x y = 0.028 by norm_num [radius, x, y]]
    linarith only [ha]
  have hh := D.fraction hne h (by constructor <;> norm_num) (by norm_num) hb
  rw [hc] at hh
  have hi : (600:ℝ) * n < m := by
    linarith only [ha, hh, mul_le_mul_of_nonneg_right ratio_inner.le (Nat.cast_nonneg n)]
  exact_mod_cast hi

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
