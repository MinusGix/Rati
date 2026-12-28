/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UnknownSpeed
import Mathlib.Probability.ConditionalProbability

/-!
# A pointwise obstruction to learning magnitude

Averaging is a proof technique. The unknown exponent can be fixed
for the whole sequence of experiments. The impossibility holds for
every interval of positive length, even far below the critical speed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Rati.Learning MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y : ℝ}

/-- Randomized tests with different pointwise limiting power cannot
separate two rewards of the same sign. Only almost everywhere limits
in the unknown exponent are required. -/
theorem test_limits (hμ : μ ≪ volume) (h : label x = label y)
    (f : ∀ n, (Fin n → Bool) → ℝ) (hf : ∀ n a, f n a ∈ Icc (0 : ℝ) 1)
    {p q : ℝ}
    (hp : ∀ᵐ α ∂μ, Tendsto (fun n => ((family n x).law α).expect (f n)) atTop (𝓝 p))
    (hq : ∀ᵐ α ∂μ, Tendsto (fun n => ((family n y).law α).expect (f n)) atTop (𝓝 q)) :
    p = q := by
  have hx := LawFamily.average_test (F := fun n => family n x) μ hf hp
  have hy := LawFamily.average_test (F := fun n => family n y) μ hf hq
  have hu : |p - q| ≤ 0 := le_of_tendsto_of_tendsto ((hx.sub hy).abs)
    (same_sign hμ h) (Eventually.of_forall fun n => abs_expect_sub_le_tvDist _ _ _
      (fun a => (hf n a).1) (fun a => (hf n a).2))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)

variable {Y : Type*} [MetricSpace Y]

/-- Convergence in probability defined on the finite record law at
each horizon. A joint probability space across horizons is unnecessary. -/
def LearnsAt (E : ∀ n, (Fin n → Bool) → Y) (x : ℝ) (u : Y) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((family n x).law α).expect
    (fun a => if ε ≤ dist (E n a) u then 1 else 0)) atTop (𝓝 0)

theorem learned_eq (hμ : μ ≪ volume) (h : label x = label y)
    {E : ∀ n, (Fin n → Bool) → Y} {u v : Y}
    (hx : ∀ᵐ α ∂μ, LearnsAt E x u α) (hy : ∀ᵐ α ∂μ, LearnsAt E y v α) : u = v := by
  by_contra hne
  let ε := dist u v / 2
  have he : 0 < ε := half_pos (dist_pos.mpr hne)
  let f (n : ℕ) (a : Fin n → Bool) : ℝ := if ε ≤ dist (E n a) u then 1 else 0
  have hf (n a) : f n a ∈ Icc (0 : ℝ) 1 := by unfold f; split <;> norm_num
  have hp : ∀ᵐ α ∂μ, Tendsto (fun n => ((family n x).law α).expect (f n)) atTop (𝓝 0) :=
    hx.mono fun _ ht => ht ε he
  refine zero_ne_one (test_limits hμ h f hf hp ?_)
  filter_upwards [hy] with α hα
  have ht := (hα ε he).const_sub (1 : ℝ)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds (fun n => ?_)
    (fun n => by
      simpa using ((family n y).law α).expect_mono (fun a => (hf n a).2))
  conv_lhs => enter [1]; rw [← ((family n y).law α).expect_const 1]
  rw [← ProbDist.expect_sub]
  apply ProbDist.expect_mono
  intro a
  unfold f
  have hi : dist u v ≤ dist (E n a) u + dist (E n a) v := by
    simpa only [dist_comm u (E n a)] using dist_triangle u (E n a) v
  unfold ε
  split_ifs <;> linarith

/-- One rule must work at every fixed exponent in S and every
reward. The rule sees the signs and their number. -/
def Learnable (S : Set ℝ) (g : ℝ → Y) : Prop :=
  ∃ E, ∀ x, |x| ≤ 1 → ∀ α ∈ S, LearnsAt E x (g x) α

/-- Any set of possible speeds with positive Lebesgue measure suffices
for the obstruction, provided it has finite measure. -/
theorem Learnable.constant_on_sign {S : Set ℝ} (hs : MeasurableSet S)
    (hp : 0 < volume S) (hb : volume S ≠ ⊤) {g : ℝ → Y}
    (hg : Learnable S g) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : label x = label y) :
    g x = g y := by
  obtain ⟨E, he⟩ := hg
  have := cond_isProbabilityMeasure_of_finite hp.ne' hb
  exact learned_eq (μ := cond volume S) cond_absolutelyContinuous h
    (ae_cond_of_forall_mem hs (he x hx)) (ae_cond_of_forall_mem hs (he y hy))

end Rati.SLT.DiscountProbe.UnknownSpeed
