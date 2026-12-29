/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AverageAction

/-! # Calibrating the frequency of an action

With a uniform prior, the best cutoff with fixed action
frequency is that frequency. The cost of a mismatch is
exactly quadratic, in addition to any sorting errors.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

theorem frequency_mem (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool) :
    frequency P f ∈ Icc (0 : ℝ) 1 := by
  have hi := (accept_continuous hc f).integrable_of_hasCompactSupport (μ := volume)
    (.of_compactSpace _)
  refine ⟨integral_nonneg fun _ => accept_nonneg _ _, ?_⟩
  exact (integral_mono hi (integrable_const (1 : ℝ)) (fun _ => accept_le_one _ _)).trans_eq
    (by simp)

theorem frequency_decomposition (hc : ∀ y, Continuous fun u => P u y)
    (f : A → Bool) (ht : t ∈ Icc (0 : ℝ) 1) :
    slab P f t = slab P f (frequency P f) + (frequency P f - t) ^ 2 / 2 := by
  rw [slab_shift hc f ht (frequency_mem hc f), sub_self, mul_zero, add_zero]

theorem frequency_risk (hc : ∀ y, Continuous fun u => P u y)
    (f : A → Bool) (ht : t ∈ Icc (0 : ℝ) 1) :
    (frequency P f - t) ^ 2 / 2 ≤ slab P f t := by
  rw [frequency_decomposition hc f ht]
  exact le_add_of_nonneg_left (slab_nonneg _ _ _)

theorem loss_shift (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool)
    (hw : w ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (B U : ℝ) :
    loss P f B U w = loss P f B U t +
      B * (t - w) ^ 2 / 2 + B * (t - w) * (frequency P f - t) := by
  change _ + B * slab P f w = (_ + B * slab P f t) + _ + _
  rw [slab_shift hc f hw ht]
  ring

theorem scaled_frequency (hc : ∀ y, Continuous fun u => P u y)
    (f : A → Bool) (ht : t ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ B) (hu : 0 ≤ U) :
    (√B * (frequency P f - t)) ^ 2 ≤ 2 * loss P f B U t := by
  have hh := (mul_le_mul_of_nonneg_left (frequency_risk hc f ht) hb).trans
    (slab_part P f B t hu)
  rw [mul_pow, sq_sqrt hb]
  linarith only [hh]

theorem loss_nonneg (P : unitInterval → ProbDist A ℝ) (f : A → Bool)
    (hb : 0 ≤ B) (hu : 0 ≤ U) (w : ℝ) : 0 ≤ loss P f B U w :=
  (mul_nonneg hb (slab_nonneg P f w)).trans (slab_part P f B w hu)

end Rati.SLT.Switch
