/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryRatio
import RatiSLT.ProbeHistory

/-! # Almost sure score convergence on adaptive finite-information paths

Two likelihood ratios, for signal shifts +1 and -1, suffice.
Each ratio has a finite limit. On a finite-information path the
two divergence corrections also converge, so the exponential of
the score and its reciprocal have finite limits simultaneously.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}

structure FinitePath (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (z : ℝ) : Prop where
  summable : Summable (fun i => H.realized X ω i ^ 2)
  limit : Tendsto (fun n => H.scorePath u X n ω) atTop (𝓝 z)

theorem FinitePath.not_growing (hf : H.FinitePath u X ω z) : ¬H.Growing X ω :=
  (H.finite_iff X ω).mpr hf.summable

theorem FinitePath.ratio (hf : H.FinitePath u X ω z) (v : ℝ) :
    Tendsto (fun n => H.signalLikelihood X n ω v / H.signalLikelihood X n ω u) atTop
      (𝓝 (Real.exp (z * (v - u) - totalDivergence (H.realized X ω) u v))) := by
  refine (((hf.limit.mul_const (v - u)).sub (divergence_limit hf.summable u v)).rexp).congr
    fun n => ?_
  rw [signalLikelihood, likelihood_ratio, scorePath_eq, designs_eq]

private theorem exp_pair {f : ℕ → ℝ} {x y : ℝ}
    (hp : Tendsto (fun n => Real.exp (f n)) atTop (𝓝 x))
    (hn : Tendsto (fun n => Real.exp (-f n)) atTop (𝓝 y)) :
    Tendsto f atTop (𝓝 (Real.log x)) := by
  have he : x * y = 1 := by
    refine tendsto_nhds_unique (hp.mul hn) ?_
    simp only [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact tendsto_const_nhds
  have hx : x ≠ 0 := left_ne_zero_of_mul (he ▸ one_ne_zero : x * y ≠ 0)
  simpa only [Real.log_exp] using hp.log hx

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_ratio (hx : Follows P H u X) (v : ℝ) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto
      (fun n => H.signalLikelihood X n ω v / H.signalLikelihood X n ω u) atTop (𝓝 c) := by
  have he := (H.coherent v).ae_ratio_limit (D := H.law u) (X := X) hx
    (fun _ => H.law_pos u)
  simpa only [signalLikelihood, designs, records, ratioProcess, law_apply] using he

theorem Follows.ae_exp_score (hx : Follows P H u X) (s : ℝ) :
    ∀ᵐ ω ∂P, ¬H.Growing X ω → ∃ c : ℝ,
      Tendsto (fun n => Real.exp (H.scorePath u X n ω * s)) atTop (𝓝 c) := by
  filter_upwards [hx.ae_ratio (u + s)] with ω hω hn
  obtain ⟨c, _, hh⟩ := hω
  have ht := divergence_limit ((H.finite_iff X ω).mp hn) u (u + s)
  refine ⟨_, (hh.mul ht.rexp).congr fun n => ?_⟩
  rw [signalLikelihood, likelihood_ratio, ← Real.exp_add, designs_eq, sub_add_cancel,
    add_sub_cancel_left, scorePath_eq]

theorem Follows.ae_finite (hx : Follows P H u X) :
    ∀ᵐ ω ∂P, ¬H.Growing X ω → ∃ z, H.FinitePath u X ω z := by
  filter_upwards [hx.ae_exp_score 1, hx.ae_exp_score (-1)] with ω hp hn h
  obtain ⟨x, hx⟩ := hp h
  obtain ⟨y, hy⟩ := hn h
  simp only [mul_one, mul_neg] at hx hy
  exact ⟨_, (H.finite_iff X ω).mp h, exp_pair hx hy⟩

end Rati.SLT.DiscountProbe.ProbePlan
