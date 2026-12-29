/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramCharge
import Rati.Condensation.WordDensity
import Rati.Condensation.DivergenceQuadratic

/-!
# A quadratic bound on the error of reference charges

The penalty for using a different law to score a report, even
conditionally, is bounded by the relative entropy of the underlying
laws. A global chi-squared estimate suffices here.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Law.Relative

variable {E X S : Type} [Fintype E] (μ ρ : Law E)

theorem chi_nonneg (u : E → ℝ) : 0 ≤ chi u μ.p.prob :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (μ.pos _).le

theorem divergence_le_chi : divergence ρ.p.prob μ.p.prob ≤ chi ρ.p.prob μ.p.prob := by
  refine Finset.sum_le_sum fun a _ => ?_
  have u := μ.pos a
  have v := ρ.pos a
  have h := log_le_sub_one_of_pos (div_pos v u)
  rw [log_div v.ne' u.ne'] at h
  unfold remainder
  refine le_trans (b := ρ.p a * (ρ.p a / μ.p a - 1) - ρ.p a + μ.p a)
    (by linarith only [mul_le_mul_of_nonneg_left h v.le]) ?_
  exact le_of_eq (by field_simp; ring)

theorem surprise_upper (x : E → X) : ρ.H x ≤ ρ.p.expect (surprise μ x) := by
  let c := fun _ : E => ()
  have y : ρ.H (fun a => (x a,c a)) = ρ.H x := ρ.H_congr (by simp [c])
  have q : μ.charge x c = surprise μ x := by
    funext a
    have e : μ.mass (fun w => (x w,c w)) (x a,c a) = μ.mass x (x a) :=
      mass_congr (by simp [c])
    rw [charge,surprise,e,show μ.mass c (c a) = 1 by simp [mass,c,μ.p.sum_eq_one],
      log_one,zero_sub]
  have k := μ.given_le_charge ρ id x c
  rw [comp_id,comp_id,comp_id,given,y,q,show ρ.H c = 0 from ρ.H_const _,sub_zero] at k
  exact k

theorem surprise_lower (x : E → X) :
    ρ.p.expect (surprise μ x) - ρ.H x ≤ divergence ρ.p.prob μ.p.prob := by
  have j : ρ.H (fun a => (id a,x a)) = ρ.H id := ρ.H_congr (by simp)
  have q : μ.charge id x = fun a => surprise μ id a - surprise μ x a := by
    funext a
    have e : μ.mass (fun w => (id w,x w)) (id a,x a) = μ.mass id (id a) :=
      mass_congr fun _ => ⟨fun h => congrArg Prod.fst h,fun h => congrArg (fun a => (a,x a)) h⟩
    rw [charge,surprise,surprise,e,neg_sub_neg]
  have k := μ.given_le_charge ρ id id x
  rw [comp_id,comp_id,comp_id,given,j,q,expect_sub] at k
  have b := divergence_mass ρ id μ.p.prob μ.p.sum_eq_one
  rw [show ρ.mass id = ρ.p.prob from funext ρ.push_id,
    show (fun a => -log (μ.p.prob (id a))) = surprise μ id by
      funext a; rw [surprise,μ.push_id]] at b
  linarith only [b,k]

theorem charge_lower (x : E → X) (s : E → S) :
    ρ.p.expect (μ.charge x s) - ρ.given x s ≤ chi ρ.p.prob μ.p.prob := by
  let y a := (x a,s a)
  have e : μ.charge x s = fun a => surprise μ y a - surprise μ s a := by
    funext a
    rw [surprise,surprise,neg_sub_neg]
    rfl
  rw [e,expect_sub,given]
  linarith only [surprise_upper μ ρ s,surprise_lower μ ρ y,divergence_le_chi μ ρ]

end Rati.Condensation.TwoReader.Histogram
