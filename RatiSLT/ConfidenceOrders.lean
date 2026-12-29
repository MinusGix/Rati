/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceInflation

/-! # Comparing confidence levels across priors

Write U for the negative log miss tolerance. The cost at level U
is the priced volume times a power of U. This preserves and
reflects comparisons by constant factors for positive powers.
-/

noncomputable section
namespace Rati.SLT.ConfidenceRadius
open MeasureTheory Set Filter SingularLearningTheory Asymptotics Real
open scoped Topology

variable {l m c : ℝ} {T U C : ℕ → ℝ}
variable {V F G : ℕ → ℝ}

/-- The log of the confidence parameter is negligible beside the log precision. -/
structure Moderate (T U : ℕ → ℝ) : Prop where
  grows : Tendsto U atTop atTop
  slow : Tendsto (fun n => log (U n) / log (T n)) atTop (𝓝 0)

theorem Moderate.maximum (h : Moderate T U) (h' : Moderate T V) :
    Moderate T (fun n => max (U n) (V n)) := by
  refine ⟨tendsto_atTop_mono (fun n => le_max_left _ _) h.grows, ?_⟩
  apply tendsto_def.mpr
  intro s hs
  filter_upwards [h.slow hs, h'.slow hs] with n hn hm
  change log (max (U n) (V n)) / log (T n) ∈ s
  rcases le_total (U n) (V n) with hu|hu
  · rw [max_eq_right hu]
    exact hm
  rw [max_eq_left hu]
  exact hn

theorem max_order (h : U =O[atTop] F) (h' : V =O[atTop] F) :
    (fun n => max (U n) (V n)) =O[atTop] F := by
  obtain ⟨a, ha⟩ := h.bound
  obtain ⟨b, hb⟩ := h'.bound
  refine IsBigO.of_bound (max a b) ?_
  filter_upwards [ha, hb] with n hn hm
  rcases le_total (U n) (V n) with hu|hu
  · rw [max_eq_right hu]
    exact hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [max_eq_left hu]
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

def cost (C T : ℕ → ℝ) (l m : ℝ) (U : ℕ → ℝ) (n : ℕ) :=
  priced C T l m n * U n ^ (l / 2)

variable (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop)
    (hu : Moderate T U) (hv : Moderate T V)
include ht hc hu

theorem cost_scale (ha : 0 < c) (l m : ℝ) :
    cost C T l m U =Θ[atTop] priced C (resolution T U c) l m := by
  refine isTheta_of_div_tendsto_nhds_ne_zero (c := c ^ (l / 2)) ?_ (by positivity)
  refine (scaled_volume ht hu.grows hu.slow ha l m).congr' ?_
  filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
  rw [cost, priced, priced, mul_assoc (C n) (laplaceScale l m (T n)),
    mul_div_mul_left _ _ hn.ne']

include hv in
theorem cost_order (hl : 0 < l) (m : ℝ) :
    cost C T l m U =O[atTop] cost C T l m V ↔ U =O[atTop] V := by
  have h := half_pos hl
  have h₁ := hu.grows.eventually (eventually_ge_atTop 0)
  have h₂ := hv.grows.eventually (eventually_ge_atTop 0)
  refine ⟨fun he => ?_, fun he => (isBigO_refl _ _).mul (he.rpow h.le h₂)⟩
  have hp : (fun n => U n ^ (l / 2)) =O[atTop] (fun n => V n ^ (l / 2)) := by
    obtain ⟨a, ha⟩ := he.bound
    refine IsBigO.of_bound a ?_
    filter_upwards [ha, hc.eventually (eventually_gt_atTop 0),
      ht.eventually (laplaceScale_eventually_pos (lam := l) (theta := m))] with n hn he hl'
    rw [cost, cost, norm_mul, norm_mul, mul_left_comm a] at hn
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (mul_pos he hl').ne')).mp hn
  refine (hp.rpow (inv_pos.mpr h).le (h₂.mono fun _ hn => rpow_nonneg hn _)).congr' ?_ ?_
  · exact h₁.mono fun _ hn => rpow_rpow_inv hn h.ne'
  exact h₂.mono fun _ hn => rpow_rpow_inv hn h.ne'

end Rati.SLT.ConfidenceRadius
