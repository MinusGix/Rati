/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordAtom

/-! # Deterministic implementation of a record-based retention rule

Under the fair experiment every complete binary record has the same
probability. Rounding once in absolute score order controls the error
in all signal and reward shares, uniformly over both prior weights.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Irrationality Rati.Learning MeasureTheory Set ProductModel Atom Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {r ρ p z : ℝ}
variable [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ι → Ω → Bool} {U : (ι → Bool) → ℝ}

def onRecord (Y : ι → Ω → Bool) (U : (ι → Bool) → ℝ) (ω : Ω) : ℝ :=
  U (fun i => Y i ω)

def recordRound (d : ι → ℝ) (U : (ι → Bool) → ℝ) :=
  roundRule (fun a => |score d 0 a|) U

omit [MeasurableSpace Ω] in
theorem recordRound_binary (d : ι → ℝ) (Y : ι → Ω → Bool) (U : (ι → Bool) → ℝ) :
    BinaryRule (onRecord Y (recordRound d U)) := fun _ => roundRule_binary _ _ _

theorem recordRound_valid (hx : IsProbeSample P d z Y) (U : (ι → Bool) → ℝ) :
    Retention (onRecord Y (recordRound d U)) :=
  ⟨(measurable_of_finite _).comp hx.joint_law.measurable, (recordRound_binary d Y U).unit⟩

theorem fair_share (hx : IsProbeSample P d 0 Y) (U f : (ι → Bool) → ℝ) :
    weightedMean P (onRecord Y U) (onRecord Y f) = (∑ x, U x * f x) / ∑ x, f x := by
  unfold weightedMean onRecord
  rw [hx.integral_joint (fun a => U a * f a), hx.integral_joint f]
  simp only [ProbDist.expect, probeChannel_apply, fair_likelihood, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by positivity)]

theorem recordRound_error (hx : IsProbeSample P d 0 Y)
    (hu : ∀ x, U x ∈ Icc (0 : ℝ) 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ a, 0 < f a)
    (ho : ∀ a b, |score d 0 a| ≤ |score d 0 b| → f a ≤ f b)
    (hm : ∀ a, f a ≤ actionCap ^ Fintype.card ι * ∑ b, f b) :
    |weightedMean P (onRecord Y U) (onRecord Y f) -
      weightedMean P (onRecord Y (recordRound d U)) (onRecord Y f)| ≤
        actionCap ^ Fintype.card ι / 2 := by
  rw [fair_share hx, fair_share hx]
  exact roundRule_error (Z := fun a => |score d 0 a|) hu (fun x => (hf x).le)
    (Finset.sum_pos (fun _ _ => hf _) Finset.univ_nonempty) ho (pow_nonneg actionCap_mem.1.le _) hm

variable (hx : IsProbeSample P d 0 Y) (hd : ∀ i, |d i| ≤ 1)
    (hu : ∀ x, U x ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
include hx hd hu hr hρ

theorem round_signal (hp : 0 ≤ p) :
    let f := onRecord Y (fun a => signalMoment r ρ p (likelihood d a))
    |weightedMean P (onRecord Y U) f - weightedMean P (onRecord Y (recordRound d U)) f| ≤
      actionCap ^ Fintype.card ι / 2 :=
  recordRound_error hx hu
    (fun _ => signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hρ hp)
    (fun _ _ => signalMoment_mono hr hρ hp) (signal_atom hd hr hρ hp)

theorem round_reward (hp : 0 < p) :
    let f := onRecord Y (fun a => fullMoment r ρ p (likelihood d a))
    |weightedMean P (onRecord Y U) f - weightedMean P (onRecord Y (recordRound d U)) f| ≤
      actionCap ^ Fintype.card ι / 2 :=
  recordRound_error hx hu
    (fun _ => (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _) hρ hp hr).1)
    (fun _ _ => fullMoment_mono hr hρ hp) (reward_atom hd hr hρ hp)

end Rati.SLT.DiscountProbe.Local
