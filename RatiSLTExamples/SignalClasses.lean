/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryDichotomy
import RatiSLTExamples.SignalLocality

/-!
# Which reward and speed pairs can be told apart?

All zero signals and all exponents above 1 / 2 give equivalent
stream laws. Outside that class each distinct observable pair
gives a mutually singular law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter BinaryEvidence MeasureTheory
open scoped Topology

def finiteEnergy (x b : ℝ) : Prop := x = 0 ∨ 1 / 2 < b

def sameClass (x b y c : ℝ) : Prop :=
  (x = y ∧ b = c) ∨ (finiteEnergy x b ∧ finiteEnergy y c)

variable {x y b c : ℝ}

theorem path_summable : Summable (fun i => path x b i ^ 2) ↔ finiteEnergy x b := by
  have he : ¬ Summable (fun i => decay b (i + 1) ^ 2) ↔ b ≤ 1 / 2 := by
    rw [← cumulative_decay_diverges_iff, cumulative_diverges_iff]
    exact not_congr (summable_nat_add_iff 1 (f := fun i => decay b i ^ 2))
  constructor
  · intro hs
    by_cases hx : x = 0
    · exact Or.inl hx
    refine Or.inr (lt_of_not_ge fun hb => he.mpr hb ?_)
    simp only [path, mul_pow] at hs
    exact (hs.mul_right (x ^ 2)⁻¹).congr fun _ => mul_inv_cancel_right₀ (by positivity) _
  · rintro (rfl | hb)
    · simp [path]
    have hs : Summable (fun i => decay b (i + 1) ^ 2) :=
      by_contra fun h => hb.not_ge (he.mp h)
    simp only [path, mul_pow]
    exact hs.mul_right _

private theorem sub_summable {u v : ℕ → ℝ}
    (hu : Summable (fun i => u i ^ 2)) (hv : Summable (fun i => v i ^ 2)) :
    Summable (fun i => (v i - u i) ^ 2) :=
  ((hu.add hv).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
    linarith only [sq_nonneg (v i + u i)]

private theorem slow_mem (hbc : b < c)
    (hs : Summable (fun i => (path y c i - path x b i) ^ 2)) : finiteEnergy x b := by
  by_cases hx : x = 0
  · exact Or.inl hx
  have ht : Tendsto (fun i : ℕ => (↑(i+1) : ℝ) ^ (b-c) * y) atTop (𝓝 0) := by
    have hl := ((tendsto_rpow_neg_atTop (sub_pos.mpr hbc)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const y
    simpa only [neg_sub, Function.comp_def, zero_mul] using hl
  refine path_summable.mp ((hs.mul_left 4).of_norm_bounded_eventually_nat ?_)
  filter_upwards [ht.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < |x| / 2 by
    rw [abs_zero]; positivity))] with i hi
  have hu : |x| ≤ 2 * |(↑(i+1) : ℝ) ^ (b-c) * y - x| := by
    have hh := abs_sub_abs_le_abs_sub x ((↑(i+1) : ℝ) ^ (b-c) * y)
    rw [abs_sub_comm] at hh
    linarith only [hh, hi]
  simp only [path]
  rw [Real.norm_of_nonneg (sq_nonneg _), decay_factor c b i, mul_comm _ (decay b _),
    mul_assoc, ← mul_sub, mul_pow, mul_pow]
  have hl := pow_le_pow_left₀ (abs_nonneg x) hu 2
  rw [mul_pow, sq_abs, sq_abs] at hl
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (decay b (i + 1)))]

private theorem ordered_class (hbc : b < c)
    (hs : Summable (fun i => (path y c i - path x b i) ^ 2)) :
    finiteEnergy x b ∧ finiteEnergy y c := by
  have hx := slow_mem hbc hs
  refine ⟨hx, path_summable.mp ?_⟩
  have hs' : Summable (fun i => (path x b i - path y c i) ^ 2) := by
    simpa only [sub_sq_comm (path x _ _) (path y _ _)] using hs
  simpa only [sub_sub_cancel] using sub_summable hs' (path_summable.mpr hx)

theorem difference_iff :
    Summable (fun i => (path y c i - path x b i) ^ 2) ↔ sameClass x b y c := by
  constructor
  · intro hs
    rcases lt_trichotomy b c with h | rfl | h
    · exact Or.inr (ordered_class h hs)
    · have ht : finiteEnergy (y-x) b := by
        apply path_summable.mp
        simpa only [path, mul_sub] using hs
      rcases ht with he | he
      · exact Or.inl ⟨(sub_eq_zero.mp he).symm, rfl⟩
      exact Or.inr ⟨Or.inr he, Or.inr he⟩
    · exact Or.inr (ordered_class h (by
        simpa only [sub_sq_comm (path x _ _) (path y _ _)] using hs)).symm
  · rintro (⟨rfl, rfl⟩ | ⟨hx, hy⟩)
    · simp
    exact sub_summable (path_summable.mpr hx) (path_summable.mpr hy)

theorem path_bound (hx : |x| ≤ 1) (hb : 0 ≤ b) (i : ℕ) : |path x b i| ≤ 1 := by
  rw [path, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (abs_decay_le_one hb (Nat.succ_pos i))

theorem path_ac_iff (hx : |x| ≤ 1) (hb : 0 ≤ b) (hy : |y| ≤ 1) (hc : 0 ≤ c) :
    streamLaw (path x b) ≪ streamLaw (path y c) ↔ sameClass x b y c :=
  (ac_iff (path_bound hx hb) (path_bound hy hc)).trans difference_iff

theorem path_singular_iff (hx : |x| ≤ 1) (hb : 0 ≤ b) (hy : |y| ≤ 1) (hc : 0 ≤ c) :
    streamLaw (path x b) ⟂ₘ streamLaw (path y c) ↔ ¬ sameClass x b y c :=
  (singular_iff (path_bound hx hb) (path_bound hy hc)).trans (not_congr difference_iff)

end Rati.SLT.DiscountProbe.Ages.SpeedBand
