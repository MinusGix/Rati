/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExperimentMixture
import Mathlib.Probability.ConditionalProbability

/-!
# A hidden event that erases an experiment

On an event S a family produces a record from the experiment. Outside
S the law is fixed. An observed erasure and the original label can
simulate this mixture by sampling the nuisance parameter conditional
on S. The erasure symbol may be a valid label, provided that label
already produces the fallback law on S.
-/

noncomputable section
namespace Rati.SLT.LawFamily

open Rati.Learning MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {T A B : Type*} [MeasurableSpace T] [Fintype A] [Fintype B]
  (P : LawFamily T A) (μ : Measure T) [IsProbabilityMeasure μ]
  {S : Set T} (hs : MeasurableSet S) (q : ProbDist A ℝ)

/-- The observed law if everything outside S is replaced by q. -/
def erase (hs : MeasurableSet S) (q : ProbDist A ℝ) : LawFamily T A where
  law := by classical exact S.piecewise P.law (fun _ => q)
  measurable a := by
    classical
    have h : Measurable (S.piecewise (fun t => P.law t a) (fun _ => q a)) :=
      (P.measurable a).piecewise hs measurable_const
    convert h using 1
    ext t
    by_cases ht : t ∈ S <;> simp [piecewise, ht]

theorem erase_of_mem {t : T} (ht : t ∈ S) : (P.erase hs q).law t = P.law t :=
  by classical exact piecewise_eq_of_mem S P.law (fun _ => q) ht

theorem erase_of_notMem {t : T} (ht : t ∉ S) : (P.erase hs q).law t = q :=
  by classical exact piecewise_eq_of_notMem S P.law (fun _ => q) ht

/-- When S has zero probability, the conditional simulator is never
used and may return its fallback law. -/
def retained (S : Set T) (q : ProbDist A ℝ) : ProbDist A ℝ :=
  if h : μ S = 0 then q else
    have := cond_isProbabilityMeasure h
    P.average (cond μ S)

theorem retained_apply (a : A) :
    μ.real S * P.retained μ S q a = ∫ t in S, P.law t a ∂μ := by
  by_cases h : μ S = 0
  · simp [measureReal_def, h, Measure.restrict_eq_zero.mpr h]
  have hp : (μ S).toReal ≠ 0 := (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'
  simp only [retained, dite_eq_right h, average_apply, ProbabilityTheory.cond,
    integral_smul_measure,
    measureReal_def, ENNReal.toReal_inv, smul_eq_mul, mul_inv_cancel_left₀ hp]

theorem average_erase (a : A) :
    (P.erase hs q).average μ a =
      (1 - μ.real S) * q a + μ.real S * P.retained μ S q a := by
  rw [average_apply, ← integral_add_compl hs ((P.erase hs q).integrable μ a),
    retained_apply, ← probReal_compl_eq_one_sub hs, add_comm]
  congr 1
  · rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_congr_fun hs.compl fun _ ht => by rw [erase_of_notMem P hs q ht]
  · exact setIntegral_congr_fun hs fun _ ht => by rw [erase_of_mem P hs q ht]

theorem real_le_one (μ : Measure T) [IsProbabilityMeasure μ] (S : Set T) : μ.real S ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

variable [DecidableEq B]

/-- A label is revealed with the probability of S and replaced by b₀
otherwise. No separate bit indicates whether it was erased. -/
def report (μ : Measure T) [IsProbabilityMeasure μ] (S : Set T) (b₀ b : B) :=
  ProbDist.mix (μ.real S) measureReal_nonneg (real_le_one μ S)
    (ProbDist.dirac b₀) (ProbDist.dirac b)

def reportFamily (hs : MeasurableSet S) (b₀ b : B) : LawFamily T B :=
  erase ⟨fun _ => ProbDist.dirac b, fun _ => measurable_const⟩ hs (ProbDist.dirac b₀)

theorem average_report (b₀ b : B) : (reportFamily hs b₀ b).average μ = report μ S b₀ b := by
  ext a
  rw [reportFamily, average_erase, retained_apply]
  simp only [setIntegral_const, smul_eq_mul, report, ProbDist.mix_apply]

/-- Simulating from the visible label requires a single channel across
the possible states. The fallback obligation only involves b₀. -/
theorem simulate (b₀ b : B) (K : Channel B A ℝ) (h₀ : K b₀ = q)
    (h : K b = P.retained μ S q) :
    (report μ S b₀ b).bind K.kernel = (P.erase hs q).average μ := by
  ext a
  change (report μ S b₀ b).expect (fun y => K y a) = _
  rw [report, ProbDist.expect_mix, ProbDist.expect_dirac, ProbDist.expect_dirac,
    h₀, h, average_erase]

end Rati.SLT.LawFamily
