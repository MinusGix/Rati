/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EntropyBlend
import Rati.Condensation.ParityParallelCosts
import Rati.Condensation.BlockMasks

/-!
# Noise and the entropy of a separate transcript
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {I J A B : Type} [Fintype I] [Fintype J]
  {n m : Noise} (x : Axis I) (y : Axis J)
  (f : I → A) (g : J → B)

/-- The fraction of fresh fair source pairs needed to raise the noise. -/
def refresh (n m : Noise) := (m.p - n.p) / (1/2 - n.p)

theorem refresh_mem (up : n.p < m.p) : refresh n m ∈ Ioo (0 : ℝ) 1 := by
  have a := sub_pos.mpr n.small
  exact ⟨div_pos (sub_pos.mpr up) a,
    (div_lt_one a).mpr (sub_lt_sub_right m.small _)⟩

theorem refresh_eq (n m : Noise) :
    m.p = (1-refresh n m)*n.p + refresh n m/2 := by
  have h := div_mul_cancel₀ (m.p-n.p) (sub_pos.mpr n.small).ne'
  unfold refresh
  linarith only [h]

/-- Increasing the noise is a mixture with the independent law. -/
theorem refresh_table (n m : Noise) (w : I × J) :
    (Axis.table m x y).p w =
      (1 - refresh n m) * (Axis.table n x y).p w +
        refresh n m * (x.marginal.prod y.marginal).p w := by
  have e := refresh_eq n m
  simp only [Axis.table_apply,Law.prod_apply,cell]
  split <;> rw [e] <;> ring

/-- For a pair of separate messages the entropy of the transcript
increases, since its marginals are fixed. -/
theorem transcript_mono (up : n.p < m.p) :
    (Axis.table n x y).H (send f g) ≤ (Axis.table m x y).H (send f g) := by
  have bound : (Axis.table n x y).H (send f g) ≤
      (x.marginal.prod y.marginal).H (send f g) := by
    rw [show send f g = Prod.map f g from rfl,Law.prod_H,
      ← (Axis.fst n x y).H f,← (Axis.snd n x y).H g]
    exact (Axis.table n x y).H_pair_le _ _
  exact Law.H_blend (refresh_mem up) (refresh_table x y n m) bound

end Rati.Condensation.NoisyParity.Masks.Parallel
