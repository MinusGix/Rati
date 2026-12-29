/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CenteredLimits

/-! # Changing the oracle cutoff in Fisher units

The linear term in the risk difference is the displacement
of the actual high-action frequency from the chosen center.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}

def actionShift (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (G m : ℝ) :=
  G * frequency P f - m

theorem loss_from_center (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool)
    (hg : 0 < G) (hm : m ∈ Icc 0 G) (hw : w ∈ Icc (0 : ℝ) 1) (U : ℝ) :
    loss P f (G ^ 2) U w = loss P f (G ^ 2) U (m / G) +
      (m - G * w) ^ 2 / 2 + (m - G * w) * actionShift P f G m := by
  rw [loss_shift hc f hw (show m / G ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg hm.1 hg.le, (div_le_one hg).mpr hm.2⟩), actionShift]
  field_simp

theorem loss_at_offset (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool)
    (hg : 0 < G) (hm : m ∈ Icc 0 G) (ht : m + d ∈ Icc 0 G) (U : ℝ) :
    loss P f (G ^ 2) U ((m + d) / G) =
      loss P f (G ^ 2) U (m / G) + d ^ 2 / 2 - d * actionShift P f G m := by
  rw [loss_from_center hc f hg hm (show (m + d) / G ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg ht.1 hg.le, (div_le_one hg).mpr ht.2⟩), mul_div_cancel₀ _ hg.ne']
  ring

theorem optimal_frequency_order {g : A → Bool} (hc : ∀ y, Continuous fun u => P u y)
    (hg : 0 < G) (hm : m ∈ Icc 0 G) (hw : w ∈ Icc (0 : ℝ) 1) (hb : G * w < m)
    (hf : Optimal P f (G ^ 2) U w) (hj : Optimal P g (G ^ 2) U (m / G)) :
    actionShift P f G m ≤ actionShift P g G m := by
  have he := hf g
  rw [loss_from_center hc f hg hm hw, loss_from_center hc g hg hm hw] at he
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hb)).mp (by linarith only [he, hj f])

end Rati.SLT.Switch
