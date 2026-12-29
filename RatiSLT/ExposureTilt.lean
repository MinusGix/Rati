/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordTilt
import RatiSLT.EndpointExposure

/-! # An endpoint change of law for the complete history

The normalized weight on the whole history has both its
second and inverse moments controlled by the same exponential.
Tilts of inverse square root strength keep those moments
bounded as information grows.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {L s₀ : ℝ}
variable {t : ℝ}
variable {c : ℝ}

theorem exposure_tilt (hL : 1 ≤ L) (hi : ∀ i, info (S.m i) (S.d i) ≤ L ^ 2)
    (ht : 0 ≤ t) (hu : t * L ^ 2 ≤ 1 / 4) (n : ℕ) :
    ∃ f, Tilt (S.pooledFamily n) (point high) meanGap
      (t * (cosh L ^ 2)⁻¹ * S.exposure n / 2) (exp (8 * t ^ 2 * S.exposure n)) f := by
  let A := fun i : Fin n => Row (S.m i)
  let P (i : Fin n) := recordFamily (S.m i) (S.d i)
  let u (i : Fin n) := t * (cosh L ^ 2)⁻¹ * info (S.m i) (S.d i) / 2
  let b (i : Fin n) := 8 * t ^ 2 * info (S.m i) (S.d i)
  let f (i : Fin n) := recordWeight (S.m i) t (S.d i)
  have hh (i) : Tilt (P i) (point high) meanGap (u i) (exp (b i)) (f i) :=
    record_tilt hL (hi i) ht hu
  have ha : ∑ i, (S.people n i : ℝ) * u i = t * (cosh L ^ 2)⁻¹ * S.exposure n / 2 := by
    rw [Schedule.exposure, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by unfold u Schedule.people; ring
  have hb : ∑ i, (S.people n i : ℝ) * b i = 8 * t ^ 2 * S.exposure n := by
    rw [Schedule.exposure, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold b Schedule.people; ring
  rw [← ha, ← hb]
  exact ⟨_, Tilt.panels (A := A) (N := S.people n) (Q := S.pooledFamily n) hh fun _ => rfl⟩

theorem BoundedInfo.exposure_tilts (hi : BoundedInfo S) (hs : Pooled S 1) (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∀ᶠ n in atTop,
      ∃ f, Tilt (S.pooledFamily n) (point high) meanGap (c * √(S.exposure n)) B f := by
  obtain ⟨L, hL, h⟩ := hi.per_record
  let A := 2 * c * cosh L ^ 2
  have hA : 0 < A := by have := cosh_pos L; unfold A; positivity
  have ht := (tendsto_const_nhds (x := A)).div_atTop (tendsto_sqrt_atTop.comp hs.exposure)
  have hu := ht.mul_const (L ^ 2)
  rw [zero_mul] at hu
  refine ⟨exp (8 * A ^ 2), exp_pos _, ?_⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0),
    hu.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn he
  have hp := sqrt_pos.mpr hn
  let t := A / √(S.exposure n)
  have hh := exposure_tilt hL h (div_pos hA hp).le he.le n
  have hx : t * (cosh L ^ 2)⁻¹ * S.exposure n / 2 = c * √(S.exposure n) := by
    have := cosh_pos L
    unfold t A
    field_simp
    rw [sq_sqrt hn.le]
  have hy : 8 * t ^ 2 * S.exposure n = 8 * A ^ 2 := by
    unfold t
    rw [div_pow, sq_sqrt hn.le]
    field_simp
  rw [← hx, ← hy]
  exact hh

end Rati.SLT.DiscountProbe.FreshPanel
