/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CostBoundary
import Rati.Learning.LinearizedBoundary
import Rati.Learning.BoundaryIntegral

/-! # Exact second and higher corrections to posterior peaks

A single event works for all finite depths, all real coefficients
above one and all constant perturbations. It also records the two
directions of the critical score excursions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}
open LogEpoch
variable {d x : ℝ} {Z : ℕ → ℝ}
open NormalBand Local Real
variable {B : ℝ → ℝ}
variable {k : ℕ} {p : ℝ}

structure Refined (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.Typical X ω where
  score : IteratedLaw (fun n => H.timePath X n ω) (fun n => H.standardized X n ω ^ 2)
  signed : ∀ k : ℕ, ∀ c : ℝ, ∀ u ∈ ({1, -1} : Set ℝ),
    ∃ᶠ n in atTop, iterated k 1 (H.timePath X n ω) + c < H.standardized X n ω ^ 2 ∧
      0 < u * H.scorePath 0 X n ω

namespace Refined

variable (h : H.Refined X ω)
include h

theorem direct : IteratedLaw (fun n => H.timePath X n ω) (H.directLevel X ω) := by
  refine h.score.transfer (c := 2) ?_
  filter_upwards [h.toTypical.direct_distance] with n hn
  rw [abs_of_pos (sub_pos.mpr hn.1)]
  linarith only [hn.2]

theorem latent : IteratedLaw (fun n => H.timePath X n ω)
    (fun n => exp (H.latentLevel X ω n)) := by
  obtain ⟨_, he⟩ := h.toTypical.bounded_gap
  exact h.direct.transfer he

theorem linear : IteratedLaw (fun n => H.timePath X n ω)
    (linearReport (fun n => H.timePath X n ω) (H.latentLevel X ω)) :=
  h.latent.linearize

theorem law (k : ℕ) (hp : 0 ≤ p) : H.CostLaw X ω (iterated k p) :=
  ⟨h.toTypical, iterated_boundary k hp, h.direct.law k hp⟩

theorem direct_second :
    UpperLimit (fun n =>
      let w := log (log (H.timePath X n ω))
      (H.directLevel X ω n - 2 * w) / log w) 3 :=
  h.direct.second_order

theorem latent_second :
    UpperLimit (fun n =>
      let w := log (log (H.timePath X n ω))
      w * (H.latentLevel X ω n - log (2 * w)) / log w) (3 / 2) := by
  let f (n : ℕ) :=
    let w := LogEpoch.scale (H.timePath X n ω)
    w * (H.latentLevel X ω n - log (2 * w)) / log w
  have hh : UpperLimit (fun n => 2 * f n) 3 := by
    refine h.linear.second_order.transfer ?_
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => ?_
    simp only [f, linearReport, tangent, leading, LogEpoch.scale]
    ring
  constructor
  · intro b hb
    filter_upwards [hh.eventual (2 * b) (by linarith only [hb])] with n hn
    exact (mul_lt_mul_iff_right₀ zero_lt_two).mp hn
  intro b hb
  exact (hh.frequent (2 * b) (by linarith only [hb])).mono fun n hn =>
    (mul_lt_mul_iff_right₀ zero_lt_two).mp hn

end Refined

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_refined (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.Refined X ω := by
  have he := ae_all_iff.mpr fun k : ℕ =>
    ae_all_iff.mpr fun p : {q : ℚ // 1 ≤ (q : ℝ)} =>
      hx.ae_score_law hb (iterated_boundary k (zero_le_one.trans p.property))
  have hh := ae_all_iff.mpr fun k : ℕ =>
    hx.ae_score_excess hb (iterated_boundary k zero_le_one)
      ((iterated_iff k zero_le_one).not.mpr (lt_irrefl _))
  filter_upwards [hx.ae_typical hb, he, hh] with ω hω hs hc ht
  exact ⟨hω ht, IteratedLaw.of_rat ht fun k p => hs k p ht, fun k => hc k ht⟩

end Rati.SLT.DiscountProbe.ProbePlan
