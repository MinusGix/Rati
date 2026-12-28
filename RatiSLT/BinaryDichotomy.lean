/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryComparison
import RatiSLT.Cumulative

/-!
# A dichotomy for histories of bounded binary predictors

When the squared predictor gap has divergent sum the likelihood
eventually favors the true predictor by an exponential factor in
the accumulated gap. Otherwise the entire infinite streams have
the same null events.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression DiscountProbe MeasureTheory Set Filter
open scoped Topology

def gap (u v : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, (v i - u i) ^ 2

def logProb (u : ℕ → ℝ) (n : ℕ) (s : Stream) :=
  Real.log (truth u n (ProbDist.samplePrefix n s))

variable {u v : ℕ → ℝ}

theorem gap_strength (u v : ℕ → ℝ) (n : ℕ) :
    gap u v n = strength ((fun i : Fin n => v i) - (fun i : Fin n => u i)) :=
  (Fin.sum_univ_eq_sum_range (fun i => (v i - u i) ^ 2) n).symm

theorem gap_diverges (h : ¬ Summable fun i => (v i - u i) ^ 2) :
    Tendsto (gap u v) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => sq_nonneg _)).mp h

theorem ae_projection (h : ¬ Summable fun i => (v i - u i) ^ 2) :
    ∀ᵐ s ∂streamLaw u,
      Tendsto (fun n => projection (fun i : Fin n => u i)
        ((fun i : Fin n => v i) - (fun i : Fin n => u i)) (ProbDist.samplePrefix n s) / gap u v n)
        atTop (𝓝 0) := by
  let w (i : ℕ) := v (i - 1) - u (i - 1)
  have he (n : ℕ) : strength (cumulative w n) = gap u v n := by
    simp [strength_cumulative, gap, w]
  have hs := coord_sample u 1
  simp only [mul_one] at hs
  have ht := hs.ae_projection_div_strength (w := w) (by
    simp_rw [he]; exact gap_diverges h)
  filter_upwards [ht] with s hs'
  refine hs'.congr' (Eventually.of_forall fun n => ?_)
  simp only [he, w, Nat.add_sub_cancel, mul_one]
  rw [projection, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem ae_separation (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (h : ¬ Summable fun i => (v i - u i) ^ 2) :
    ∀ᵐ s ∂streamLaw u, ∀ᶠ n in atTop,
      logProb v n s + curvature / 2 * gap u v n < logProb u n s := by
  filter_upwards [ae_projection h] with s hs
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos curvature_pos)),
    (gap_diverges h).eventually (eventually_gt_atTop 0)] with n hn hp
  have he := log_ratio (fun i : Fin n => u i) (fun i : Fin n => v i) (ProbDist.samplePrefix n s)
  have hl := (kl_bounds (u := fun i : Fin n => u i) (v := fun i => v i)
    (fun i => hu i) (fun i => hv i)).1
  rw [← gap_strength] at hl
  unfold logProb truth
  linarith only [he, hl, (div_lt_iff₀ hp).mp hn]

theorem stream_singular (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (h : ¬ Summable fun i => (v i - u i) ^ 2) :
    streamLaw u ⟂ₘ streamLaw v := by
  have h' : ¬ Summable fun i => (u i - v i) ^ 2 := by
    simpa only [sub_sq_comm (u _) (v _)] using h
  refine Measure.MutuallySingular.mk (ae_iff.mp (ae_separation hu hv h))
    (ae_iff.mp (ae_separation hv hu h')) ?_
  intro s _
  by_contra hn
  have ht := not_or.mp (show ¬(¬(∀ᶠ n in atTop,
      logProb v n s + curvature / 2 * gap u v n < logProb u n s) ∨
    ¬(∀ᶠ n in atTop, logProb u n s + curvature / 2 * gap v u n < logProb v n s)) from hn)
  obtain ⟨n, h₁, h₂⟩ := ((not_not.mp ht.1).and (not_not.mp ht.2)).exists
  have hp (a b : ℕ → ℝ) : 0 ≤ curvature / 2 * gap a b n := by
    have hc := curvature_pos
    unfold gap
    positivity
  linarith only [h₁, h₂, hp u v, hp v u]

theorem ac_iff (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    streamLaw u ≪ streamLaw v ↔ Summable fun i => (v i - u i) ^ 2 := by
  refine ⟨fun ha => by_contra fun h => ?_, stream_ac⟩
  exact (NeZero.ne (streamLaw u)) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    ha (stream_singular hu hv h))

theorem singular_iff (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    streamLaw u ⟂ₘ streamLaw v ↔ ¬ Summable fun i => (v i - u i) ^ 2 := by
  refine ⟨fun he h => ?_, stream_singular hu hv⟩
  exact (NeZero.ne (streamLaw u))
    (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular (stream_ac h) he)

end Rati.SLT.BinaryEvidence
