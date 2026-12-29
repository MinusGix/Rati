/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.FollowupOdds

/-!
# Weak evidence can require infinitely many posterior forecasts

Along any branch where the follow-up distinguishes two hypotheses,
their limiting log odds have no atoms. The signal may fade fast
enough that all hypotheses survive on every such branch.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel JointOverlap
open scoped Topology

variable {Θ : Type} [Fintype Θ] {k : ℕ} {π : ProbDist Θ ℝ} {r : ℕ → ℝ}

theorem fading (g : ∀ s, ¬ (fixed r).Growing coord s) : Tendsto r atTop (𝓝 0) := by
  have a := ((finite_iff _ _ _).mp (g (fun _ => false))).tendsto_atTop_zero.sqrt
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have u : Tendsto (fun n => Real.sqrt ((r n)^2)) atTop (𝓝 (Real.sqrt 0)) :=
    a.comp (tendsto_add_atTop_nat 1)
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at u
  exact u

private theorem avoids (l : Tendsto r atTop (𝓝 0)) (v : ∀ m, r m ≠ 0)
    {f : ℕ → ℝ} {a c : ℝ} (b : ℕ → Bool) (e : ℝ) (p : e ≠ 0)
    (h : ∀ᶠ m in atTop, f m - a = -2 * sign (b m) * r m * e) :
    ∀ᶠ m in atTop, f m ≠ c := by
  by_cases w : a = c
  · subst c
    filter_upwards [h] with m hm
    apply sub_ne_zero.mp
    rw [hm]
    have t : sign (b m) ≠ 0 := by cases b m <;> norm_num [sign]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) t) (v m)) p
  have d : Tendsto f atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have z := (l.abs.const_mul 2).mul_const |e|
    rw [abs_zero, mul_zero, zero_mul] at z
    apply z.congr'
    filter_upwards [h] with m hm
    have t : |sign (b m)| = 1 := by cases b m <;> norm_num [sign]
    rw [Real.dist_eq, hm, abs_mul, abs_mul, abs_mul, t]
    norm_num
  exact d.eventually_ne w

variable (F : Θ → ProbePlan) (d : Row k → Θ → ℝ)
  (b : (fixed r).Bounded) (g : ∀ s, ¬ (fixed r).Growing coord s)
  (v : ∃ᶠ m in atTop, r m ≠ 0)

include b g v

theorem diffuse_odds (p : ∀ i, 0 < π i) (z i j : Θ) (c : ℝ) :
    let H := followupFamily F (fixed r) d
    ∀ᵐ s ∂(H z).actionLaw 1, d (history coord k s) i ≠ d (history coord k s) j →
      logOdds i j (limitPosterior π H (fun _ => 1) z (p z) s) ≠ c := by
  intro H
  let f (s) := logOdds i j (limitPosterior π H (fun _ => 1) z (p z) s)
  let A := {s : Stream | d (history coord k s) i ≠ d (history coord k s) j ∧ f s = c}
  have a : MeasurableSet A := by
    have t := measurable_limitPosterior H (fun _ => 1) (p z)
    have e : Measurable f := ((measurable_pi_apply i).comp t).log.sub
      ((measurable_pi_apply j).comp t).log
    exact ((continuous_history k).measurable
      (MeasurableSet.of_discrete (s := {y | d y i ≠ d y j}))).inter (e (measurableSet_singleton c))
  obtain ⟨φ, t, h⟩ := exists_seq_forall_of_frequently v
  apply (followup_fair b g (F z) (fun a => d a z) _).mpr
  suffices l : ∀ᵐ s ∂streamLaw 0, s ∉ A by
    filter_upwards [l] with s hs u e
    exact hs ⟨u, e⟩
  apply toggle_null a φ
  filter_upwards [toggle_limit F d b g p z i j] with s hs
  have y := t.eventually (eventually_ge_atTop k)
  by_cases w : d (history coord k s) i = d (history coord k s) j
  · filter_upwards [y] with m hm ha
    exact ha.1 (by rwa [toggle_history hm])
  have u : ∀ᶠ m in atTop, f (toggle (φ m) s) ≠ c :=
    avoids (f := fun m => f (toggle (φ m) s)) (a := f s) ((fading g).comp t) h
      (fun m => s (φ m)) _ (sub_ne_zero.mpr w) (y.mono fun m hm => hs _ hm)
  exact u.mono fun m hm ha => hm ha.2

end Rati.SLT.DiscountProbe.ProbePlan
