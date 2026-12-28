/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeTube
import RatiSLT.ProbePath
import Rati.Learning.TubeTargets

/-! # Absorbing the past before a successful block -/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Tube Real LogEpoch
variable {K a ε : ℝ} {f : ℝ → ℝ} {k : ℕ}

theorem trial_shadows {δ : ℝ} (hb : H.Bounded) (hf : Curve K f) (ht : H.Growing X ω)
    (he : 0 < δ) (ha : 0 < a) (ha' : 1 / a < δ)
    (h : ∀ n, 0 < H.trial f K a j n (history X n ω))
    (hs : ∀ i, H.timePath X i ω ≤ start j + 1 → |H.scorePath 0 X i ω / start j| < δ)
    (hd : ∀ x t, 0 ≤ t → t ≤ start j + 1 →
      |f ((x - t) / start j ^ 2) - f (x / start j ^ 2)| < δ) :
    Shadows (fun n => H.scorePath 0 X n ω) (fun n => H.timePath X n ω) f (3 * δ) (start j) := by
  obtain ⟨i, hi⟩ := exists_hit ht (start j)
  obtain ⟨k, hk⟩ := exists_hit ht (start (j + 1))
  intro n hn
  have hp := hb.overshoot (start_ge _) hi
  have hu (m) := zero_le_two.trans (H.time_ge X m ω)
  rcases le_total n i with hni | hni
  · have hm := (H.time_mono X ω hni).trans hp
    apply absorb (hs n hm) (hd _ _ (hu n) hm)
    simpa only [sub_self, zero_div, hf.zero, abs_zero] using he
  rw [← start_sq] at hn
  have hnk := (hk.before (H.time_mono X ω) n).mp hn
  exact absorb (hs i hp) (hd _ _ (hu i) hp) ((trial_path ha h hi hk hni hnk.le).trans ha')

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_visits (hx : Follows P H 0 X) (hb : H.Bounded) (hf : Curve K f) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      Visits (fun n => H.scorePath 0 X n ω) (fun n => H.timePath X n ω) f := by
  have he := ae_all_iff.mpr fun m : ℕ =>
    hx.ae_tube hb hf (show 1 ≤ (m : ℝ) + 1 from le_add_of_nonneg_left (by positivity))
  filter_upwards [he, hx.line_bound.ae_bound (H.time_ge X) (by norm_num : (2 : ℝ) < 3)]
    with ω hω hC ht ε hε
  obtain ⟨C, _, hc⟩ := hC
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hs := start_top.eventually (early C hδ)
  have hd := start_top.eventually (hf.early_shift hδ)
  refine ((hω m).and_eventually (hs.and hd)).mono fun j hj => ?_
  have hh := trial_shadows hb hf ht hδ (by positivity) hm hj.1
    (fun i hi => hj.2.1 _ _ (H.time_ge X i ω) hi (hc i)) hj.2.2
  rwa [show 3 * (ε / 3) = ε by ring] at hh

/-- One full-measure event covers every continuous target, on histories
where the information clock grows without bound. -/
theorem Follows.ae_universal (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      Tube.Universal (fun n => H.scorePath 0 X n ω) (fun n => H.timePath X n ω) := by
  obtain ⟨A, B, hc, ha⟩ := Tube.tests
  have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hx.ae_visits hb (hc i j)
  filter_upwards [hall] with ω hω ht f hf h₀
  refine visit_of_approx (fun n => zero_le_two.trans (H.time_ge X n ω)) fun δ hd => ?_
  obtain ⟨i, j, hh⟩ := ha f hf h₀ δ hd
  exact ⟨A i j, hω i j ht, hh⟩

end Rati.SLT.DiscountProbe.ProbePlan
