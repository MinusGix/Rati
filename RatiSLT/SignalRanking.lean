/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardDensity

/-! # Exact score rankings for the three-model posterior

The ratios to compare are the ratios of two signal moments or of
a reward moment to the probability of a non-null branch. Taking
cross products avoids any condition on the signs of the scores.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {x y : ℝ}
open Atom

variable {p q r ρ : ℝ}

theorem EvenWeight.order_iff {f g : ℝ → ℝ} (hf : EvenWeight f) (hg : EvenWeight g)
    (ho : ∀ x y, |x| ∈ Ioc (0 : ℝ) 1 → |y| ∈ Ioc (0 : ℝ) 1 → |x| < |y| →
      g x * f y < f x * g y) :
    direct (likelihood d a) g * direct (likelihood d b) f ≤
      direct (likelihood d a) f * direct (likelihood d b) g ↔ |score d 0 a| ≤ |score d 0 b| := by
  constructor
  · intro h
    by_contra! hs
    have hh := hf.strict hg hs ho
    rw [mul_comm, mul_comm (direct (likelihood d b) f)] at hh
    exact h.not_gt hh
  exact fun hs => hf.order hg hs fun x y hx hy hxy => (ho x y hx hy hxy).le

theorem mixed_evidence_pos (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (d : ι → ℝ) (a : ι → Bool) :
    0 < r * likelihood d a 0 + mixture ρ (likelihood d a) 1 := by
  have hd := direct_pos (continuous_likelihood d a) (likelihood_pos _ _)
  have hl := latent_pos (continuous_likelihood d a) (likelihood_pos _ _)
  have h₀ := likelihood_pos d a 0
  simp only [mixture, Pi.one_apply]
  positivity

theorem signal_rank_iff (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 ≤ p) (hpq : p < q) :
    signalMoment r ρ q (likelihood d a) * signalMoment r ρ p (likelihood d b) ≤
      signalMoment r ρ p (likelihood d a) * signalMoment r ρ q (likelihood d b) ↔
    |score d 0 a| ≤ |score d 0 b| := by
  have hq := hp.trans hpq.le
  simp only [signalMoment, signal_density (continuous_likelihood _ _) ρ hp,
    signal_density (continuous_likelihood _ _) ρ hq, div_mul_div_comm]
  rw [div_le_div_iff_of_pos_right
    (mul_pos (mixed_evidence_pos hr hρ d a) (mixed_evidence_pos hr hρ d b))]
  exact (density_even ρ hp).order_iff (density_even ρ hq)
    (fun _ _ => density_strict hρ hpq)

theorem reward_rank_iff (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    fullMoment r ρ p (likelihood d a) * signalMoment r ρ 0 (likelihood d b) ≤
      signalMoment r ρ 0 (likelihood d a) * fullMoment r ρ p (likelihood d b) ↔
    |score d 0 a| ≤ |score d 0 b| := by
  simp only [signalMoment, fullMoment, signal_density (continuous_likelihood _ _) ρ le_rfl,
    reward_density (continuous_likelihood _ _) ρ hp, div_mul_div_comm]
  rw [div_le_div_iff_of_pos_right
    (mul_pos (mixed_evidence_pos hr hρ d a) (mixed_evidence_pos hr hρ d b))]
  exact (density_even ρ le_rfl).order_iff (reward_even ρ hp.le)
    (fun _ _ => reward_density_strict hρ hp)

end Rati.SLT.DiscountProbe.Local
