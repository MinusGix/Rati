/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProtocolPosterior
import RatiSLTExamples.WeakLimits
import RatiSLTExamples.ProductRecovery

/-!
# Recovery under adaptive demonstrations

The learner observes the selected multipliers, including any recorded
randomization. At zero reward the consistency criterion for the known
and latent models is the same as for fixed designs, with divergence of
the realized strength in probability.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates
open scoped Topology ENNReal

variable {E : ℕ → Type*} [∀ n, Fintype (E n)] {Q : ∀ n, Protocol n (E n)}

private theorem finite_box : volume box ≠ ⊤ := by rw [box_volume]; norm_num

private theorem positive_box : 0 < volume box := by rw [box_volume]; norm_num

private theorem necessary (hq : ∀ n, (Q n).Bounded)
    {f : W → ℝ} (hf : Measurable f) (hb : ∀ w ∈ box, |f w| ≤ 1)
    (h : Tendsto (fun n => (Q n).meanCost volume box (fun w => w 0 ^ 2) f 0) atTop (𝓝 0)) :
    Protocol.Grows Q 0 := by
  exact Protocol.grows_of_meanCost hq (by norm_num : |(0 : ℝ)| ≤ 1)
    box_measurable finite_box positive_box (by fun_prop) square_mem_unit hf hb
    (by rw [square_prior_mean]; norm_num) h

theorem adaptive_known_iff (hq : ∀ n, (Q n).Bounded) :
    Tendsto (fun n => (Q n).meanCost volume box (fun w => w 0 ^ 2) (fun w => w 0) 0)
      atTop (𝓝 0) ↔ Protocol.Grows Q 0 := by
  have hb : ∀ w ∈ box, |w 0| ≤ 1 := fun _ hw => abs_coord_le hw 0
  refine ⟨necessary hq (by fun_prop) hb, fun h => ?_⟩
  have he : HasLLCExponentsOn volume box (fun w => (w 0 - 0) ^ 2) ((0 + 1) / 2) 1 := by
    simpa only [sub_zero, prior_zero] using xSq_exponents (a := 0) le_rfl
  simpa only [sub_zero] using h.mean_signal hq (f := fun w : W => w 0) (u := 0)
    (by norm_num) he box_measurable finite_box positive_box (by fun_prop) hb

theorem adaptive_latent_iff (hq : ∀ n, (Q n).Bounded) :
    Tendsto (fun n => (Q n).meanCost volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1) 0)
      atTop (𝓝 0) ↔ Protocol.Grows Q 0 := by
  let f : W → ℝ := fun w => w 0 * w 1
  have hf : Measurable f := by unfold f; fun_prop
  have hb : ∀ w ∈ box, |f w| ≤ 1 := fun _ hw => abs_prod_le hw
  refine ⟨necessary hq hf hb, fun h => ?_⟩
  have he : HasLLCExponentsOn volume box (fun w => (f w - 0) ^ 2) (1 / 2) 2 := by
    simp only [f, sub_zero, mul_pow]
    rw [← prior_zero]
    exact base_plain
  have hp := h.mean_signal hq (f := f) (u := 0) (by norm_num) he box_measurable
    finite_box positive_box hf hb
  have hb' : Tendsto (fun n => (Q n).meanCost volume box base f 0) atTop (𝓝 0) := by
    simp only [f, sub_zero, mul_pow] at hp
    exact hp
  refine coordinate_tendsto_of_bound
    (fun n => (Q n).meanCost_nonneg box_measurable (fun _ _ => sq_nonneg _) f 0) ?_ hb'
  intro n δ hδ hδ'
  have hc (x : E n) : (Q n).cost volume box (fun w => w 0 ^ 2) f x ≤
      2 / (-Real.log δ) + (δ ^ 2)⁻¹ * (Q n).cost volume box base f x :=
    coordinate_cost_le (continuous_likelihood ((Q n).design x) ((Q n).actions x))
      (fun _ => (likelihood_pos _ _ _).le) hδ hδ'
  have hx := ((Q n).law 0).expect_mono hc
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul] at hx
  exact hx

end Rati.SLT.DiscountProbe
