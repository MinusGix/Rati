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

theorem divergence_bound {q : E → ℝ} (v : ∀ i, 0 ≤ q i) :
    divergence q μ.p.prob ≤ chi q μ.p.prob := by
  refine Finset.sum_le_sum fun a _ => ?_
  have u := μ.pos a
  rcases (v a).eq_or_lt with h|h
  · simp only [← h,remainder,zero_mul,sub_zero,zero_add,zero_sub,neg_sq]
    exact le_of_eq (by field_simp)
  have b := log_le_sub_one_of_pos (div_pos h u)
  rw [log_div h.ne' u.ne'] at b
  unfold remainder
  refine le_trans (b := q a * (q a / μ.p a - 1) - q a + μ.p a)
    (by linarith only [mul_le_mul_of_nonneg_left b h.le]) ?_
  exact le_of_eq (by field_simp; ring)

theorem divergence_le_chi : divergence ρ.p.prob μ.p.prob ≤ chi ρ.p.prob μ.p.prob :=
  divergence_bound μ ρ.p.nonneg

variable {F : Type} [Fintype F]

theorem surprise_map_upper (κ : Law F) (p : F → E) (x : E → X) :
    κ.H (x ∘ p) ≤ κ.p.expect (surprise μ x ∘ p) := by
  let c := fun _ : E => ()
  have y : κ.H (fun a => ((x ∘ p) a,(c ∘ p) a)) = κ.H (x ∘ p) := κ.H_congr (by simp [c])
  have q : μ.charge x c = surprise μ x := by
    funext a
    have e : μ.mass (fun w => (x w,c w)) (x a,c a) = μ.mass x (x a) :=
      mass_congr (by simp [c])
    rw [charge,surprise,e,show μ.mass c (c a) = 1 by simp [mass,c,μ.p.sum_eq_one],
      log_one,zero_sub]
  have k := μ.given_le_charge κ p x c
  rwa [given,y,q,show κ.H (c ∘ p) = 0 from κ.H_const _,sub_zero] at k

theorem surprise_upper (x : E → X) : ρ.H x ≤ ρ.p.expect (surprise μ x) :=
  surprise_map_upper μ ρ id x

theorem surprise_map_lower (κ : Law F) (p : F → E) (x : E → X) :
    κ.p.expect (surprise μ x ∘ p) - κ.H (x ∘ p) ≤ divergence (κ.mass p) μ.p.prob := by
  have j : κ.H (fun a => (p a,(x ∘ p) a)) = κ.H p :=
    κ.H_congr fun a b => ⟨fun e => congrArg Prod.fst e,fun e => by simp [e]⟩
  have q : μ.charge id x = fun a => surprise μ id a - surprise μ x a := by
    funext a
    have e : μ.mass (fun w => (id w,x w)) (id a,x a) = μ.mass id (id a) :=
      mass_congr fun _ => ⟨fun h => congrArg Prod.fst h,fun h => congrArg (fun a => (a,x a)) h⟩
    rw [charge,surprise,surprise,e,neg_sub_neg]
  have k := μ.given_le_charge κ p id x
  rw [id_comp,given,j,q,show (fun a => surprise μ id a - surprise μ x a) ∘ p =
    fun a => (surprise μ id ∘ p) a - (surprise μ x ∘ p) a from rfl,expect_sub] at k
  have b := divergence_mass κ p μ.p.prob μ.p.sum_eq_one
  rw [show (fun a => -log (μ.p.prob (p a))) = surprise μ id ∘ p by
    funext a; rw [comp_apply,surprise,μ.push_id]; rfl] at b
  linarith only [b,k]

theorem surprise_lower (x : E → X) :
    ρ.p.expect (surprise μ x) - ρ.H x ≤ divergence ρ.p.prob μ.p.prob := by
  rw [← show ρ.mass id = ρ.p.prob from funext ρ.push_id]
  exact surprise_map_lower μ ρ id x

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
