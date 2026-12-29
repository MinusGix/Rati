/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordBounds

/-! # Posterior concentration in successive disjoint bands

Fix the reward magnitude law and a rule W prescribing how far each
clock window should extend, given its starting value. If the largest
magnitude has zero mass, there are deterministic windows and disjoint
bands of magnitudes with posterior mass tending to one throughout
the corresponding windows. Neither the signal nor the probes need
to be chosen in advance.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Filter Set ProductModel ProductModel.Edge ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r a b c ε : ℝ}

variable {W : ℕ → ℝ → ℝ}

def bandError (j : ℕ) : ℝ := 1 / (j + 1)

theorem bandError_pos (j : ℕ) : 0 < bandError j := by unfold bandError; positivity

theorem bandError_zero : Tendsto bandError atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def windowEnd (W : ℕ → ℝ → ℝ) (j : ℕ) (T : ℝ) := max (T + 1) (W j T)

structure ConcentrationBands (μ : Measure ℝ) (W : ℕ → ℝ → ℝ) where
  radius : ℕ → ℝ
  start : ℕ → ℝ
  increasing : StrictMono radius
  within : ∀ j, radius j < priorRadius μ
  late : ∀ j : ℕ, (j : ℝ) + 2 ≤ start j
  separate : ∀ j, windowEnd W j (start j) < start (j + 1)
  low : ∀ j, ∀ z : ControlledRecord (priorRadius μ), start j ≤ z.clock →
    z.mass μ {x | |x| ≤ radius j} < bandError j / 2
  high : ∀ j, ∀ z : ControlledRecord (priorRadius μ),
    z.clock ≤ windowEnd W j (start j) →
    z.mass μ (outside (radius (j + 1))) < bandError j / 2

namespace ConcentrationBands

theorem exists_bands [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
    (h₀ : μ (ProductModel.unitInterval ∩ edge (priorRadius μ)) = 0)
    (ha : a < priorRadius μ) (W : ℕ → ℝ → ℝ) :
    ∃ B : ConcentrationBands μ W, B.radius 0 = a := by
  let R := priorRadius μ
  let A := {x : ℝ // x < R}
  have h (j : ℕ) (x : A) (L : ℝ) :
      ∃ (T : ℝ) (y : A), j + 2 ≤ T ∧ L < T ∧ x.val < y.val ∧
        (∀ z : ControlledRecord R, T ≤ z.clock →
          z.mass μ {t | |t| ≤ x.val} < bandError j / 2) ∧
        (∀ z : ControlledRecord R, z.clock ≤ windowEnd W j T →
          z.mass μ (outside y.val) < bandError j / 2) := by
    have hp := half_pos (bandError_pos j)
    obtain ⟨t, ht⟩ := ControlledRecord.uniform_low hμ x.property hp
    let T := max (max t (j + 2)) (L + 1)
    have hv : ∀ᶠ b in 𝓝[<] R, b ∈ Ioo x.val R := Ioo_mem_nhdsLT x.property
    obtain ⟨b, hb, hy⟩ := (hv.and
      (ControlledRecord.uniform_high hμ h₀ (windowEnd W j T) hp)).exists
    refine ⟨T, ⟨b, hb.2⟩, le_max_of_le_left (le_max_right _ _),
      (lt_add_one L).trans_le (le_max_right _ _), hb.1, fun z hz => ?_, hy⟩
    exact ht z ((le_max_of_le_left (le_max_left _ _)).trans hz)
  choose T y ht using h
  let next := fun (j : ℕ) (p : A × ℝ) =>
    (y j p.1 p.2, windowEnd W j (T j p.1 p.2))
  let f : ℕ → A × ℝ := Nat.rec (motive := fun _ => A × ℝ) (⟨a, ha⟩, 0) next
  let hs := fun j => ht j (f j).1 (f j).2
  refine ⟨⟨fun j => (f j).1.val, fun j => T j (f j).1 (f j).2, ?_,
    fun j => (f j).1.property, fun j => (hs j).1, ?_, ?_, ?_⟩, rfl⟩
  · exact strictMono_nat_of_lt_succ fun j => (hs j).2.2.1
  · exact fun j => (hs (j + 1)).2.1
  · exact fun j => (hs j).2.2.2.1
  exact fun j => (hs j).2.2.2.2

variable (B : ConcentrationBands μ W)

def window (j : ℕ) := Icc (B.start j) (windowEnd W j (B.start j))

theorem small (j : ℕ) (z : ControlledRecord (priorRadius μ)) (hz : z.clock ∈ B.window j) :
    z.mass μ {x | |x| ≤ B.radius j} + z.mass μ (outside (B.radius (j + 1))) < bandError j :=
  (add_lt_add (B.low j z hz.1) (B.high j z hz.2)).trans_eq (add_halves _)

theorem start_top : Tendsto B.start atTop atTop :=
  tendsto_atTop_mono (fun j => (le_add_of_nonneg_right zero_le_two).trans (B.late j))
    tendsto_natCast_atTop_atTop

theorem start_mono : StrictMono B.start :=
  strictMono_nat_of_lt_succ fun j =>
    (lt_add_one (B.start j)).trans ((max_lt_iff.mp (B.separate j)).1)

end ConcentrationBands
end Rati.SLT.DiscountProbe
