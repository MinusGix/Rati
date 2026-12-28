/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorSupport
import RatiSLTExamples.SpeedExperiment
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The posterior when the speed is a nuisance parameter

Use independent priors on reward and speed. For every bounded measurable
cost, the full posterior report approaches the one from the decoded
three-outcome experiment in mean square under the prior predictive.
This also holds at each fixed reward with supported limiting outcomes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Rati.Learning MeasureTheory Filter Set LawFamily
open scoped Topology

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem family_continuous (n : ℕ) (a : Fin n → Bool) :
    Continuous (fun z : ℝ × ℝ => (family n z.1).law z.2 a) := by
  change Continuous (fun z : ℝ × ℝ =>
    BinaryRegression.law (fun _ : Fin n => decay z.2 n * z.1) a)
  refine (BinaryRegression.continuous_law a).comp
    (f := fun (z : ℝ × ℝ) (_ : Fin n) => decay z.2 n * z.1) ?_
  refine continuous_pi fun i => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  exact ((Real.continuous_const_rpow hn.ne').comp continuous_snd.neg).mul continuous_fst

def records (n : ℕ) : LawFamily ℝ (Fin n → Bool) where
  law := record μ n
  measurable a := ((family_continuous n a).stronglyMeasurable.integral_prod_right'
    (ν := μ)).measurable

theorem label_measurable (f : Option Bool → ℝ) : Measurable fun x => f (label x) := by
  have he (x : ℝ) : f (label x) =
      if x = 0 then f none else if 0 < x then f (some true) else f (some false) := by
    by_cases h : x = 0
    · simp [h, label]
    · by_cases hx : 0 < x <;> simp [h, hx, label]
  simp_rw [he]
  exact Measurable.ite (measurableSet_singleton _)
    measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

def summaries : LawFamily ℝ (Option Bool) where
  law := summary μ
  measurable b := label_measurable (fun s => LawFamily.report μ (Iio (1 / 2)) none s b)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (g : ℝ → ℝ)

def fullCost (n : ℕ) := (records μ n).posterior ν g

def reducedCost := (summaries μ).posterior ν g

def gap (n : ℕ) (a : Fin n → Bool) :=
  (reducedCost μ ν g (readSign n a) - fullCost μ ν g n a) ^ 2

variable {μ ν g}

theorem gap_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : UnitCost ν g)
    (n : ℕ) (a : Fin n → Bool) : gap μ ν g n a ∈ Icc (0 : ℝ) 1 := by
  have hi := (summaries μ).posterior_mem h (readSign n a)
  have hj := (records μ n).posterior_mem h a
  unfold gap reducedCost fullCost
  refine ⟨sq_nonneg _, ?_⟩
  nlinarith only [hi.1, hi.2, hj.1, hj.2]

theorem predictive_gap (hμ : μ ≪ volume) (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    (hν : ∀ᵐ x ∂ν, |x| ≤ 1) (h : UnitCost ν g) :
    Tendsto (fun n => ((records μ n).average ν).expect (gap μ ν g n)) atTop (𝓝 0) := by
  have ht := discrepancy_tendsto (records μ) (fun _ => summaries μ) decode (generate μ) h
    (hν.mono fun _ hx => decode_limit hμ ha hx)
    (Eventually.of_forall fun x => generate_limit hμ x)
  simp only [decode, discrepancy_ofDet] at ht
  exact ht

/-- The reward x is fixed. The expectation averages over the exponent
and the noisy signs, not over the true reward. -/
theorem fixed_gap (hμ : μ ≪ volume) (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    (hν : ∀ᵐ x ∂ν, |x| ≤ 1) (h : UnitCost ν g) {x : ℝ}
    (hs : AbsCont (summary μ x) ((summaries μ).average ν)) :
    Tendsto (fun n => (record μ n x).expect (gap μ ν g n)) atTop (𝓝 0) :=
  transfer_prior (records μ) (summaries μ) (generate μ) (x := x) hs
    (Eventually.of_forall fun y => generate_limit hμ y) (generate_limit hμ x)
    (gap_mem μ h) (predictive_gap hμ ha hν h)

/-- A fixed limit on all outputs supported at x gives convergence of
the full posterior cost to that number. -/
theorem fixed_constant (hμ : μ ≪ volume) (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    (hν : ∀ᵐ x ∂ν, |x| ≤ 1) (h : UnitCost ν g) {x c : ℝ}
    (hx : |x| ≤ 1) (hs : AbsCont (summary μ x) ((summaries μ).average ν))
    (hc : c ∈ Icc (0 : ℝ) 1)
    (he : ∀ b, summary μ x b ≠ 0 → reducedCost μ ν g b = c) :
    Tendsto (fun n => (record μ n x).expect (fun a => (fullCost μ ν g n a - c) ^ 2))
      atTop (𝓝 0) := by
  let f (b) := (reducedCost μ ν g b - c) ^ 2
  have hf (b) : f b ∈ Icc (0 : ℝ) 1 := by
    have hi := (summaries μ).posterior_mem h b
    unfold f reducedCost
    exact ⟨sq_nonneg _, by nlinarith only [hi.1, hi.2, hc.1, hc.2]⟩
  have hz : (summary μ x).expect f = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : summary μ x b = 0
    · rw [hb, zero_mul]
    · simp [f, he b hb]
  have ht := transfer_tv (f := fun _ => f) (fun _ b => hf b)
    (decode_limit hμ ha hx) (by simp only [hz]; exact tendsto_const_nhds)
  simp only [decode, Channel.ofDet, ProbDist.expect_bind, ProbDist.expect_dirac] at ht
  have hu := (ht.add (fixed_gap hμ ha hν h hs)).const_mul 2
  rw [zero_add, mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => Finset.sum_nonneg fun a _ => mul_nonneg ((record μ n x).nonneg _) (sq_nonneg _))
    fun n => ?_
  rw [← ProbDist.expect_add, ← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro a
  dsimp only [f, gap]
  nlinarith only [sq_nonneg (2 * reducedCost μ ν g (readSign n a) - fullCost μ ν g n a - c)]

end Rati.SLT.DiscountProbe.UnknownSpeed
