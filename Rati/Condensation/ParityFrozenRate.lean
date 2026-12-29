/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenBudget

/-!
# Necessary asymptotic rates for simulation in both directions

The interval of test rates is open. The two limiting comparisons
are consequences of interior tests and continuity.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Filter Topology Channel.MixtureBudget

theorem extend_ratio {s : Set ℝ} (hs : IsClosed s)
    (hi : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ratio t ∈ s)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : ratio z ∈ s := by
  have hcl : closure (Ioo (0 : ℝ) (1 / 2)) = Icc (0 : ℝ) (1 / 2) := closure_Ioo (by norm_num)
  have hc : ContinuousOn ratio (closure (Ioo (0 : ℝ) (1 / 2))) := by
    rw [hcl]
    exact ratio_continuous
  refine closure_minimal ?_ hs (hc.image_closure ⟨z, hcl.symm ▸ hz, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  exact hi t ht

namespace Device
variable (D : Device) {M N : ℕ → ℕ} {e : ℕ → ℝ}

/-- To approximate a growing gate stream with vanishing error,
every ratio below the upper endpoint obstruction is eventually
too small. -/
theorem necessary_flags
    (h : ∀ᶠ i in atTop, (D.flags.iid (M i)).Simulates (D.gates.iid (N i)) (e i))
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 0))
    {c : ℝ} (hc : 0 ≤ c) (ht : c < ratio (1 / 2)) :
    ∀ᶠ i in atTop, c * N i < M i := by
  obtain ⟨t, hi, lo⟩ : ∃ t ∈ Ioo (0 : ℝ) (1 / 2), c < ratio t := by
    by_contra! hh
    exact ht.not_ge (extend_ratio (s := Iic c) isClosed_Iic (fun i h' => hh i h')
      (by constructor <;> norm_num : (1 : ℝ)/2 ∈ Icc (0 : ℝ) (1 / 2)))
  obtain ⟨x, y, hxy, hne⟩ := around hi
  refine D.affine.necessary h hn he (x := x) (y := y) hc ?_
  rw [D.ratio_eq, hxy]
  exact mul_lt_mul_of_pos_right lo (D.flag_pos hne)

/-- Conversely, a simulator of a growing flag stream must also
spend a positive fraction of the target count in gates. -/
theorem necessary_gates
    (h : ∀ᶠ i in atTop, (D.gates.iid (M i)).Simulates (D.flags.iid (N i)) (e i))
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 0))
    {c : ℝ} (hc : 0 ≤ c) (ht : c * ratio 0 < 1) :
    ∀ᶠ i in atTop, c * N i < M i := by
  obtain ⟨t, hi, lo⟩ : ∃ t ∈ Ioo (0 : ℝ) (1 / 2), c * ratio t < 1 := by
    by_contra! hh
    exact ht.not_ge (extend_ratio (s := {r | 1 ≤ c * r})
      (isClosed_le continuous_const (continuous_const.mul continuous_id)) (fun i h' => hh i h')
      (by constructor <;> norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)))
  obtain ⟨x, y, hxy, hne⟩ := around hi
  refine D.affine.symm.necessary h hn he (x := x) (y := y) hc ?_
  rw [D.ratio_eq, hxy, ← mul_assoc]
  exact mul_lt_of_lt_one_left (D.flag_pos hne) lo

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
