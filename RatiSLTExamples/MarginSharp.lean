/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledBalance
import RatiSLT.RecordFloor
import RatiSLT.BatchCommon
import RatiSLT.TwoReportGates
import Rati.Learning.BinaryScore
import Rati.Learning.TriangularScore

/-!
# One draw attains the lower constant

A truth with population mean m produces a single bit with chance
(1+m)/2. The gap between the two actions is m. Copying the bit
has regret |m|(1-|m|)/2.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

namespace OneDraw
open Panels BinaryLink TwoReports Rati.Math

local instance : Nonempty Population := ⟨neutral⟩

abbrev size (_ : Unit) : ℕ := 1

def sample (_ : Unit) (μ : Population) : ProbDist Bool ℝ :=
  bit ((1 + moment 1 μ) / 2) (by
    have h := abs_le.mp (mean_signal_bound μ)
    constructor <;> linarith)

theorem sample_eq (μ : Population) (a : Bool) : sample () μ a =
    if a then (1 + moment 1 μ) / 2 else 1 - (1 + moment 1 μ) / 2 := by
  cases a <;> simp [sample, bit]

theorem continuous : ContinuousLaws sample := by
  rintro ⟨⟩ a
  have h := continuous_moment 1
  cases a <;> simp only [sample_eq, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem affine : AffineLaws (mixtures Signal) sample := by
  rintro ⟨⟩ a μ ν t ht
  cases a <;> simp [sample_eq, affine_moment 1 _ _ _ ht] <;> ring

def reward (μ : Population) (a : Bool) := if a then moment 1 μ else 0

theorem reward_continuous (a : Bool) : Continuous (fun μ => reward μ a) := by
  cases a
  · exact continuous_const
  exact continuous_moment _

theorem reward_affine (a : Bool) : (mixtures Signal).Affine (fun μ => reward μ a) := by
  cases a
  · intro μ ν t ht
    simp [reward]
  exact affine_moment _

theorem margin_exact : balancedMargin size sample (payoffGap reward true false) = 1 := by
  have he : payoffGap reward true false = moment 1 := by funext μ; simp [payoffGap, reward]
  rw [he]
  have hc := fun r => Panels.balanced_le_iff (a := r) (N := size)
    continuous (continuous_moment 1)
  apply le_antisymm
  · exact (hc 1).mpr ⟨zero_le_one, fun μ _ _ _ => (le_abs_self _).trans (mean_signal_bound μ)⟩
  have hD : separation size sample (point high) (point low) ≤ 2 := by
    rw [separation_sum, Fintype.sum_unique, size, Nat.cast_one, one_mul]
    exact ProbDist.triangular_le_two (sample () (point high)) (sample () (point low))
  have h := ((hc _).mp le_rfl).2 _ _ hD (by norm_num [point_moment, high, low])
  simpa [point_moment, high] using h

abbrev Datum := Data size (fun _ : Unit => Bool)

def experiment : LawFamily Population Datum where
  law := joint size sample
  measurable w := by
    apply Continuous.measurable
    simp only [joint, ProbDist.pi_apply, ProbDist.iid_apply]
    exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => continuous _ _

def copy (w : Datum) : Bool := w () 0

theorem copy_risk (μ : Population) :
    (joint size sample μ).expect (fun w => actionRegret reward μ (copy w)) =
    |moment 1 μ| * (1 - |moment 1 μ|) / 2 := by
  unfold joint copy
  rw [ProbDist.expect_pi_eval (fun i => (sample i μ).iid (size i)) ()
      (fun z => actionRegret reward μ (z 0)), ProbDist.iid,
    ProbDist.expect_pi_eval (fun _ : Fin (size ()) => sample () μ) 0 (actionRegret reward μ),
    ProbDist.expect, Fintype.sum_bool]
  rcases le_total 0 (moment 1 μ) with h|h
  · simp [sample_eq, actionRegret, reward, finMax_bool, abs_of_nonneg h, max_eq_left h]
    ring
  simp [sample_eq, actionRegret, reward, finMax_bool, abs_of_nonpos h, max_eq_right h]
  ring

theorem worst_exact : experiment.worstRisk (actionRegret reward) = 1 / 8 := by
  apply le_antisymm
  · refine experiment.worstRisk_le_policy (d := copy) (bounded_regret reward_continuous) ?_
    intro μ
    rw [experiment, copy_risk]
    nlinarith only [sq_nonneg (|moment 1 μ| - 1 / 2)]
  have h := (LawFamily.balanced_bounds (P := experiment) (N := size) (p := sample)
    rfl continuous affine (payoffGap_continuous reward_continuous _ _)
    (payoffGap_affine reward_affine _ _)).1
  rwa [margin_exact] at h

end OneDraw

end Rati.SLT.DiscountProbe.FreshPanel
