/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryMirror
import RatiSLT.EvidenceMean

/-!
# Posterior reports at a fixed time and on an interval

Posterior Jensen and reflection bound the absolute report times
the true law by a geometric mean of coherent weights. Its mass at
the first horizon controls the expectation at a single horizon and
the probability of any crossing up to the last horizon.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning MeasureTheory Set

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
  {u : ℕ → ℝ} {v : W → ℕ → ℝ} {g : W → ℝ} {k m n : ℕ}

def envelope (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ) (g : W → ℝ) (m : ℕ) :=
  geometric (weight μ v (fun w => g w ^ 2)) (reflected μ u v m)

theorem locality_nonneg (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ) (m : ℕ) :
    0 ≤ locality μ u v m := integral_nonneg fun _ => (Real.exp_pos _).le

variable (hv : Measurable v) (hg : Integrable g μ) (hg₂ : Integrable (fun w => g w ^ 2) μ)

include hv hg₂ in
theorem envelope_super (u : ℕ → ℝ) (m : ℕ) : SuperWeight (envelope μ u v g m) :=
  (weight_coherent hv hg₂ (fun _ => sq_nonneg _)).geometric (reflected_coherent _ hv m)

include hv hg hg₂

theorem report_path (u : ℕ → ℝ) (hn : n ≤ m) (a : Row n) :
    truth u n a * |report μ v g n a| * locality μ u v m ≤ envelope μ u v g m n a := by
  have hi : Integrable (fun w => model v n w a) μ := by
    simpa only [one_mul] using weighted_integrable hv (integrable_const (μ := μ) (1 : ℝ)) n a
  have he : report μ v g n a ^ 2 * weight μ v 1 n a ≤
      weight μ v (fun w => g w ^ 2) n a := by
    simp only [weight, Pi.one_apply, one_mul, report]
    exact posterior_supporting_line (φ := fun t => t ^ 2)
      (fun w => (model _ _ w).nonneg _) hi (weighted_integrable hv hg n a)
      (weighted_integrable hv hg₂ n a) (fun _ => sq_nonneg _)
      (fun y => ⟨2 * y, fun x => by linarith only [sq_nonneg (x - y)]⟩)
  unfold envelope geometric
  rw [← Real.sqrt_mul ((weight_coherent hv hg₂ (fun _ => sq_nonneg _)).nonneg n a)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_right_comm, mul_pow, sq_abs]
  refine (mul_le_mul_of_nonneg_right (mirror_lower u hv hn a) (sq_nonneg _)).trans ?_
  rw [mul_comm (_ * _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he ((reflected_coherent _ hv m).nonneg n a)

theorem report_expectation (u : ℕ → ℝ) (hn : n ≤ m) :
    (truth u n).expect (fun a => |report μ v g n a|) * locality μ u v m ≤
      ∑ a, envelope μ u v g m n a := by
  rw [ProbDist.expect, Finset.sum_mul]
  exact Finset.sum_le_sum (fun a _ => report_path hv hg hg₂ u hn a)

theorem report_crossing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Bool} (hX : MeasurePreserving (history X m) P (truth u m).toPMF.toMeasure)
    (hkm : k ≤ m) (hl : 0 < locality μ u v m) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ n ∈ Icc k m, δ ≤ |report μ v g n (history X n ω)|} *
      (δ * locality μ u v m) ≤ ∑ a, envelope μ u v g m k a := by
  have hc := mul_pos hδ hl
  have ht := crossing_measure (D := truth u)
    (E := fun n a => δ ≤ |report μ v g n a|) hX (truth_coherent u)
    ((envelope_super hv hg₂ u m).div hc) hkm (fun n _ hn a ha => by
      rw [le_div_iff₀ hc, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha ((truth u n).nonneg a)) hl.le).trans
        (report_path hv hg hg₂ u hn a))
  rwa [← Finset.sum_div, le_div_iff₀ hc] at ht

end Rati.SLT.BinaryEvidence
