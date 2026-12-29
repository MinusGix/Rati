/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointAlternatives
import RatiSLT.EndpointMoments
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # A family of populations with the same mean path

For u in [0,1], a fraction u^(1-a) of the population is
displaced by 2 u^a. All a in [0,1] give the same mean.
The second moment of the displacement ranges from the
square of its mean to twice its mean.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {a u : unitInterval}

def movingShare (a u : unitInterval) : unitInterval :=
  ⟨u.val ^ (1 - a.val), rpow_nonneg u.property.1 _,
    rpow_le_one u.property.1 u.property.2 (sub_nonneg.mpr a.property.2)⟩

def movingSignal (a u : unitInterval) : Signal :=
  ⟨1 - 2 * u.val ^ a.val, by
    have hp := rpow_nonneg u.property.1 a.val
    have hu := rpow_le_one u.property.1 u.property.2 a.property.1
    constructor <;> linarith⟩

def equalMeanPath (a u : unitInterval) :=
  path (point high) (point (movingSignal a u)) (movingShare a u)

theorem continuous_equalMeanPath (a : unitInterval) : Continuous (equalMeanPath a) := by
  have hc : Continuous (fun u : unitInterval => u.val ^ a.val) :=
    continuous_subtype_val.rpow_const fun _ => .inr a.property.1
  have hm : Continuous (movingSignal a) :=
    (continuous_const.sub (continuous_const.mul hc)).subtype_mk _
  have hs : Continuous fun u => (movingShare a u).val :=
    continuous_subtype_val.rpow_const fun _ => .inr (sub_nonneg.mpr a.property.2)
  have hp : Continuous fun u => point (movingSignal a u) := continuous_diracProba.comp hm
  have hf := continuous_segment.comp (continuous_const (y := point high) |>.prodMk (hp.prodMk hs))
  refine hf.congr fun u => ?_
  change LawFamily.segment _ _ _ = _
  simp only [LawFamily.segment, projIcc_of_mem _ (movingShare a u).property]
  rfl

theorem movingShare_mul (a u : unitInterval) :
    (movingShare a u).val * u.val ^ a.val = u.val := by
  rw [movingShare, ← rpow_add_of_nonneg u.property.1 (sub_nonneg.mpr a.property.2) a.property.1,
    sub_add_cancel, rpow_one]

theorem meanGap_path (a u : unitInterval) :
    meanGap (equalMeanPath a u) = 2 * u.val := by
  rw [meanGap, equalMeanPath, path_moment, point_moment, point_moment, pow_one, pow_one,
    show high.val = 1 from rfl, movingSignal]
  linarith only [movingShare_mul a u]

theorem moment_path (a u : unitInterval) :
    moment 1 (equalMeanPath a u) = 1 - 2 * u.val := by
  have hh := meanGap_path a u
  unfold meanGap at hh
  linarith

theorem equalMeanPath_zero (a : unitInterval) : equalMeanPath a 0 = point high := by
  by_cases ha : a.val = 0
  · have hh : (movingShare a 0).val = 0 := by simp [movingShare, ha]
    apply population_ext
    intro j
    simp [equalMeanPath, path_moment, hh]
  have hh : movingSignal a 0 = high := by
    apply Subtype.ext
    simp [movingSignal, zero_rpow ha, high]
  rw [equalMeanPath, hh, path_self]

end Rati.SLT.DiscountProbe.FreshPanel
