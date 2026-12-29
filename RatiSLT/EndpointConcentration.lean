/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorVariation
import RatiSLT.EndpointQuantiles

/-! # Concentration at a shared prior atom

If the discrepancy separates the atom from each other state,
the posterior mass away from the atom tends to zero in mean.
No smoothness or volume assumption on the prior is needed.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {x : W} {K : W → ℝ} {T : ℕ → ℝ} {π ν : Measure W}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] {l m : ℝ}

omit [MeasurableSingletonClass W] in
theorem weighted_event (π : Measure W) {s : Set W} (hs : MeasurableSet s) :
    weightedPrior π (eventValue s) = π.restrict s := by
  rw [weightedPrior, ← withDensity_indicator_one hs]
  congr 1
  funext w
  by_cases h : w ∈ s <;> simp [eventValue, h]

theorem endpoint_laplace_zero (π : Measure W) [IsProbabilityMeasure π]
    (hk : Measurable K) (hx : ∀ w, w ≠ x → 0 < K w) :
    Tendsto (laplaceIntegral (π.restrict {x}ᶜ) univ K) atTop (𝓝 0) := by
  have hh : ∀ᵐ w ∂π.restrict {x}ᶜ, 0 < K w :=
    (ae_restrict_mem (measurableSet_singleton x).compl).mono hx
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := π.restrict {x}ᶜ)
    (F := fun t w => Real.exp (-(t * K w))) (f := fun _ => 0) (fun _ => 1)
    (.of_forall fun t => by fun_prop)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t hu => hh.mono fun w hw => by
      simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hu hw.le)
    (integrable_const _) (hh.mono fun w hw =>
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
        (tendsto_id.atTop_mul_const hw))
  unfold laplaceIntegral
  simpa only [integral_zero, setIntegral_univ] using ht

theorem EndpointScale.outside_scale (he : EndpointScale P x K T) (hp : 0 < π.real {x})
    (hv : HasLLCExponentsOn (π.restrict {x}ᶜ) univ K l m) (hl : 0 < l) :
    ProbDist.QuantileScale (fun n => (P n).law x) (fun n => (P n).outside π x)
      (fun n => laplaceScale l m (T n)) := by
  rw [← weighted_event π (measurableSet_singleton x).compl] at hv
  exact he.posterior_scale (bounded_event (measurableSet_singleton x).compl)
    (fun w => (eventValue_mem _ w).1) hv hp hl

theorem outside_tilt {A : Type*} [Fintype A] {Q : LawFamily W A}
    {f : A → ℝ} {u B a : ℝ} (hf : Tilt Q x K u B f) (hu : 0 ≤ u)
    (hk : Measurable K) (hn : ∀ w, 0 ≤ K w)
    (hp : 0 < π.real {x}) (ha : 0 < a) :
    (Q.law x).expect (Q.outside π x) ≤ a * B +
      laplaceIntegral (π.restrict {x}ᶜ) univ K u / π.real {x} / a := by
  have hs := (measurableSet_singleton x).compl
  have ht := hf.posterior (π := π) hu hk hn (bounded_event hs)
    (fun w => (eventValue_mem _ w).1)
  rw [weighted_event π hs, mul_comm] at ht
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hf.inverse ha.le)
    (div_le_div_of_nonneg_right ((le_div_iff₀ hp).mpr ht) ha.le))
  rw [← ProbDist.expect_const_mul, div_eq_mul_inv, ← ProbDist.expect_mul_const,
    ← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro y
  have hh := hf.pos y
  obtain ⟨h₀, h₁⟩ := Q.posteriorEvent_mem π hs y
  change Q.posteriorEvent π {x}ᶜ y ≤
    a * (f y)⁻¹ + Q.posteriorEvent π {x}ᶜ y * f y * a⁻¹
  rcases le_total (f y) a with hl|hl
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact h₁.trans (by rwa [← div_eq_mul_inv, one_le_div hh])
  apply le_add_of_nonneg_of_le (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ ha]
  exact mul_le_mul_of_nonneg_left hl h₀

theorem EndpointScale.outside_zero (he : EndpointScale P x K T)
    (hx : ∀ w, w ≠ x → 0 < K w) (hp : 0 < π.real {x}) :
    Tendsto (fun n => ((P n).law x).expect ((P n).outside π x)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := he.tilts 1 one_pos
  refine tendsto_order.mpr ⟨fun _ hu => .of_forall fun n => hu.trans_le ?_, fun ε hε => ?_⟩
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (((P n).law x).nonneg _)
      ((P n).posteriorEvent_mem π (measurableSet_singleton x).compl y).1
  let a := ε / 2 / B
  have ha : 0 < a := div_pos (half_pos hε) hB
  have ht := (((endpoint_laplace_zero π he.measurable hx).comp he.grows).div_const
    (π.real {x})).div_const a
  rw [zero_div, zero_div] at ht
  filter_upwards [hb, ht.eventually (gt_mem_nhds (half_pos hε)),
    he.grows.eventually (eventually_ge_atTop 0)] with n hn hh hn'
  obtain ⟨f, hf⟩ := hn
  rw [one_mul] at hf
  refine (outside_tilt hf hn' he.measurable he.nonneg hp ha).trans_lt ?_
  rw [show a * B = ε / 2 from div_mul_cancel₀ _ hB.ne']
  exact (add_lt_add_right hh _).trans_eq (add_halves _)

end Rati.SLT.LawFamily
