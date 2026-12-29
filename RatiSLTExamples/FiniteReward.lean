/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PosteriorComposition
import RatiSLT.FeedbackInformation
import RatiSLTExamples.DelayedPower

/-! # Finite rewards and unknown discount mismatch

The observable signal is the product of reward coefficient and
mismatch amplitude. Even for strictly positive amplitudes, the
data can reveal the sign but leave the magnitude entirely hidden.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ A : Type*} [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]
  {x y : Θ → ℝ} {f : Θ → A} {α : ℝ}

theorem power_recovery_iff (ha : 0 ≤ α) :
    Tendsto (fun n =>
      (recordChannel (fun _ => powerPlan α) (fun i => x i * y i) n).deficiency
        (Channel.ofDet f)) atTop (𝓝 0) ↔
      ∀ i j, f i ≠ f j → x i * y i ≠ x j * y j ∧ α ≤ 1 / 2 := by
  have he : (powerPlan α).FairGrowth ↔ α ≤ 1 / 2 := by
    refine ⟨fun h => ?_, power_fair⟩
    obtain ⟨s, hs⟩ := h.exists
    exact (power_growing_iff α coord s).mp hs
  rw [stationary_recovery_iff (power_bounded ha)]
  simp only [he]

theorem power_statistic (ha : α ∈ Icc (0 : ℝ) (1 / 2))
    (hf : ∀ i j, f i = f j ↔ x i * y i = x j * y j) :
    Channel.LimitExperiment (recordChannel (fun _ => powerPlan α) (fun i => x i * y i))
      (Channel.ofDet f) :=
  stationary_label_limit (power_bounded ha.1) (power_fair ha.2) hf

end Rati.SLT.DiscountProbe.ProbePlan

namespace Rati.SLT.DiscountProbe.FiniteReward
open Rati.Learning Filter Set BinaryEvidence ProbePlan
open scoped Topology

variable {α : ℝ}

/-- The first bit is the sign. The second bit chooses the magnitude. -/
def reward (i : Bool × Bool) : ℝ := sign i.1 * if i.2 then 1 else 1 / 2

def amplitude (i : Bool × Bool) : ℝ := if i.2 then 1 / 2 else 1

theorem product (i : Bool × Bool) : reward i * amplitude i = sign i.1 / 2 := by
  cases h : i.2 <;> simp [reward, amplitude, h] <;> ring

def records (H : ProbePlan) := recordChannel (fun _ => H) (fun i => reward i * amplitude i)

def signRecords (H : ProbePlan) := recordChannel (fun _ => H) (fun b => sign b / 2)

theorem records_eq (H : ProbePlan) (n : ℕ) :
    records H n = (signRecords H n).ignoreSecond Bool := by
  ext i a
  simp only [records, signRecords, Channel.ignoreSecond, recordChannel, product]

theorem sign_limit (ha : α ∈ Icc (0 : ℝ) (1 / 2)) :
    Channel.LimitExperiment (records (powerPlan α)) (Channel.ofDet Prod.fst) := by
  apply power_statistic (x := reward) (y := amplitude) ha
  rintro ⟨i, b⟩ ⟨j, c⟩
  rw [product, product]
  cases i <;> cases j <;> norm_num [sign]

theorem magnitude_lower (H : ProbePlan) (n : ℕ) :
    1 / 2 ≤ (records H n).deficiency (Channel.ofDet Prod.snd) := by
  have h : (records H n).Simulates (Channel.ofDet Prod.snd) _ :=
    (Channel.best_simulation _ _).1
  have he := h.label_overlap (x := (true, false)) (y := (true, true)) (by decide)
  have hx : records H n (true, false) = records H n (true, true) := by
    rw [records_eq]
    rfl
  rw [hx, tvDist_self] at he
  linarith only [he]

theorem magnitude_deficiency (H : ProbePlan) (n : ℕ) :
    (records H n).deficiency (Channel.ofDet Prod.snd) = 1 / 2 := by
  refine le_antisymm (Channel.simulates_iff_deficiency.mp ?_) (magnitude_lower H n)
  let G : Channel (Row n) Bool ℝ := ⟨fun _ => ProbDist.uniform⟩
  refine ⟨G, fun i => ?_⟩
  change tvDist (ProbDist.dirac i.2) (G.comp (records H n) i) ≤ 1 / 2
  rw [Channel.tvDist_point, Channel.comp_apply]
  simp only [G, ← Finset.sum_mul, ProbDist.sum_eq_one, ProbDist.uniform_apply]
  norm_num

theorem posterior_square (H : ProbePlan) (n : ℕ) (s : Row n) (π ρ : ProbDist Bool ℝ) :
    ((records H n).reversal (π.prod ρ) s).expect (fun i => reward i ^ 2) =
      ρ true + ρ false / 4 := by
  have he : (fun i => reward i ^ 2) = fun i : Bool × Bool =>
      (if i.2 then (1 : ℝ) else 1 / 4) := by
    funext ⟨i, b⟩
    cases i <;> cases b <;> norm_num [reward, sign]
  rw [records_eq, he, Channel.ignoreSecond_expect (signRecords H n) π ρ s
    (fun b : Bool => if b then 1 else 1 / 4)]
  rw [ProbDist.expect, Fintype.sum_bool]
  norm_num
  ring

theorem sign_information (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (π ρ : ProbDist Bool ℝ) :
    Tendsto (fun n => mutualInfo (π.prod ρ) (records (powerPlan α) n)) atTop
      (𝓝 (entropy π)) := by
  have h := (sign_limit ha).label_info (π.prod ρ)
  rwa [Channel.map_fst_prod] at h

theorem sign_updates (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (π ρ : ProbDist Bool ℝ) :
    HasSum (meanUpdate (π.prod ρ) (fun _ => powerPlan α)
      (fun i => reward i * amplitude i)) (entropy π) := by
  have h := meanUpdate_label (π.prod ρ) (sign_limit ha)
  rwa [Channel.map_fst_prod] at h

end Rati.SLT.DiscountProbe.FiniteReward
