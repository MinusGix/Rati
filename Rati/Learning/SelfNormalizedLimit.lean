/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelfNormalized
import Rati.Learning.TimeUniform
import Rati.Learning.OccupationLimit

/-! # A pathwise Gaussian limit from predictable transform bounds

Assume a common line-crossing bound for the process and its
predictable power transforms. Weight the observed partial sums
by increments of log realized quadratic variation. On every
growing path outside a null set, every moment tends to the
corresponding standard normal moment.
-/

noncomputable section
namespace Rati.Learning.SelfNormalized
open Occupation Real Filter Finset
open scoped Topology

variable {x : ℕ → ℝ} {c : ℝ}
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℕ → ℝ}

def LineBound (P : Measure Ω) (c : ℝ) (Y : Ω → ℕ → ℝ) :=
  HasLineBound P (fun n ω => c * ∑ i ∈ range n, Y ω i) (fun n ω => clock (Y ω) n)

/-- One event giving all the deterministic estimates needed by
the moment method. -/
structure NormalPath (x : ℕ → ℝ) (c : ℝ) : Prop where
  timing : LogClock (clock x) (jump x)
  control : Controlled (clock x) (fun n => c * value x n)
  balance : Balanced (value x) (jump x)

theorem ae_normal_path (hp : c ≠ 0) (hb : ∀ ω i, |Y ω i| ≤ 1)
    (h : LineBound P c Y) (ht : ∀ k : ℕ, LineBound P c (fun ω => transform c (Y ω) k)) :
    ∀ᵐ ω ∂P, Tendsto (clock (Y ω)) atTop atTop → NormalPath (Y ω) c := by
  have he := ae_all_iff.mpr fun k : ℕ => HasLineBound.ae_bound (ht k)
    (fun n ω => clock_ge _ _) (by norm_num : (2 : ℝ) < 3)
  filter_upwards [HasLineBound.ae_lil_upper h (fun n ω => clock_ge _ _), he] with ω hh hm hg
  have hc := log_clock (hb ω) hg
  have hz : Controlled (clock (Y ω)) (fun n => c * value (Y ω) n) := by
    filter_upwards [hh hg 3 (by norm_num)] with n hn
    rw [value, ← mul_div_assoc, div_pow, sq_sqrt (clock_pos _ _).le,
      div_le_iff₀ (clock_pos _ _), mul_right_comm]
    exact hn
  refine ⟨hc, hz, ⟨value_step _, small hc hp hz⟩, hc.weights, endpoint hc hp hz, fun k => ?_⟩
  obtain ⟨a, ha, hu⟩ := hm k
  exact cancel hc hp hz k ha hu

namespace NormalPath
variable (h : NormalPath x c)
include h

theorem weights : Weights (logStep x) := by
  rw [logStep_eq h.timing]
  exact h.timing.weights

theorem moments : HasNormalMoments (logStep x) (value x) := by
  rw [logStep_eq h.timing]
  exact h.balance.normal

theorem distribution : SampleLimit (logStep x) (value x) id :=
  h.moments.distribution h.weights

end NormalPath
end Rati.Learning.SelfNormalized
