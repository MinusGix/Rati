/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeDwell
import Rati.Learning.HarmonicOrder
import Rati.Learning.HuberLocalCount

/-! # Ordinary occupation of narrow bands under adaptive harmonic probing

The upper and lower constants on the squared mismatches can be
path dependent. The plan need not have decreasing probes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
open Huber BinaryEvidence
variable {a : ℝ} {i : ℕ}

theorem growing_of_harmonic (hw : HarmonicOrder (H.infoStep X ω)) : H.Growing X ω := by
  exact tendsto_atTop_mono (fun i => (H.info_mass X ω i).trans_le (sub_le_self _ zero_le_two))
    hw.mass_top

theorem Bounded.time_le (hb : H.Bounded) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    H.timePath X i ω ≤ 2 * (i + 1 : ℝ) := by
  induction i with
  | zero => simp [timePath, clock, info, strength]
  | succ i ih =>
    rw [time_succ, Nat.cast_succ]
    linarith only [ih, hb.step (history X i ω)]

theorem harmonic_gain (hw : HarmonicOrder (H.infoStep X ω)) :
    BoundedGain (fun i => H.timePath X i ω) :=
  hw.bounded_gain (H.time_mono X ω) (fun i => H.time_succ X i ω)

def localScore (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (k m i : ℕ) :=
  (H.huber (center k m) (fun _ => radius k)).scorePath 0 X i ω

def closeTo (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :=
  let t := H.timePath X i ω
  log t ^ 2 * √t * |(|H.standardized X i ω|) - a| ≤ 1

theorem closeTo_thin (he : H.closeTo X ω a i) :
    thin (H.scorePath 0 X i ω) (H.timePath X i ω) a ∨
      thin (H.scorePath 0 X i ω) (H.timePath X i ω) (-a) := by
  have hp := sqrt_pos.mpr (zero_lt_two.trans_le (H.time_ge X i ω))
  unfold closeTo at he
  dsimp only at he
  rw [standardized_eq, abs_div, abs_of_pos hp, div_sub' hp.ne', abs_div, abs_of_pos hp,
    mul_assoc, mul_div_cancel₀ _ hp.ne', mul_comm (√(H.timePath X i ω))] at he
  rcases le_total 0 (H.scorePath 0 X i ω) with h | h
  · rw [abs_of_nonneg h] at he
    exact Or.inl he
  rw [abs_of_nonpos h, show -H.scorePath 0 X i ω - a * √(H.timePath X i ω) =
    -(H.scorePath 0 X i ω + a * √(H.timePath X i ω)) by ring, abs_neg] at he
  right
  rw [thin, neg_mul, sub_neg_eq_add]
  exact he

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_local_grid (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, HarmonicOrder (H.infoStep X ω) →
      LocalGridPath (fun i => H.scorePath 0 X i ω) (fun i => H.timePath X i ω)
        (H.infoStep X ω) (H.rawStep X ω) (H.localScore X ω) := by
  have he := hx.ae_short_grid hb (fun k m => H.huber (center k m) (fun _ => radius k))
    (fun _ _ _ a => H.huber_le _ _ a)
  filter_upwards [hx.ae_supported hb, hx.ae_short hb, he] with ω hs hh hg hw
  have ht := growing_of_harmonic hw
  exact ⟨(hs ht).clock, H.rawStep_sq X ω,
    fun k hk m => H.huber_path _ X ω (fun _ _ => hk.radius_pos) (fun _ _ _ _ _ => le_rfl),
    (hs ht).toTypical.score_log,
    hw.jumps (hs ht).clock (H.rawStep_sq X ω) (hb.time_le X ω),
    hh ht, hg ht⟩

theorem Follows.ae_close (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, HarmonicOrder (H.infoStep X ω) → UniformRare Occupation.count (H.closeTo X ω) := by
  filter_upwards [hx.ae_local_grid hb] with ω h hw
  have he := hw.ordinary (h hw).clock (fun i => H.time_succ X i ω) (h hw).rare
  exact (he.union count_weights (he.map Neg.neg)).eventually_mono count_weights
    (Eventually.of_forall fun _ _ hh => closeTo_thin hh)

end Rati.SLT.DiscountProbe.ProbePlan
