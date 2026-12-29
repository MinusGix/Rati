/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WorstPrior

/-! # Stability of posterior decisions under changing losses

The optimal expected loss under a fixed prior and its supremum
over priors are both nonexpansive in the loss function. Use
this to pass from a fixed objective to a converging sequence.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W B : Type*} [MeasurableSpace W] [Fintype B] [Nonempty B]
    {π : Measure W} [IsProbabilityMeasure π] {L : W → B → ℝ}
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : ∀ i, LawFamily W (A i)}
    {Y : Type*} [Fintype Y]
variable {J : W → B → ℝ} {r : ℝ}

theorem optimalRisk_perturb (Q : LawFamily W Y)
    (hj : BoundedLoss J) (hl : BoundedLoss L)
    (h : ∀ w b, J w b ≤ L w b + r) :
    Q.optimalRisk π J ≤ Q.optimalRisk π L + r := by
  let d := Q.posteriorAction π L
  refine (Q.optimalRisk_le hj d).trans ?_
  have hh (w) := (Q.law w).expect_mono (fun y => h w (d y))
  simp only [ProbDist.expect_add, ProbDist.expect_const] at hh
  have hi := Q.actionLoss_integrable (π := π) hl d
  have hu := integral_mono (Q.actionLoss_integrable (π := π) hj d)
    (hi.add (integrable_const _)) hh
  simp only [Pi.add_apply] at hu
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at hu
  exact hu

variable [Nonempty (ProbabilityMeasure W)]

theorem worstRisk_perturb (Q : LawFamily W Y)
    (hj : BoundedLoss J) (hl : BoundedLoss L)
    (h : ∀ w b, J w b ≤ L w b + r) :
    Q.worstRisk J ≤ Q.worstRisk L + r :=
  ciSup_le fun ρ => (Q.optimalRisk_perturb (π := (ρ : Measure W)) hj hl h).trans
    (add_le_add (Q.le_worstRisk hl _) le_rfl)

theorem worstRisk_stable (Q : LawFamily W Y)
    (hj : BoundedLoss J) (hl : BoundedLoss L)
    (h : ∀ w b, |J w b - L w b| ≤ r) :
    |Q.worstRisk J - Q.worstRisk L| ≤ r := by
  have hu := Q.worstRisk_perturb (r := r) hj hl
    (fun w b => by linarith only [(abs_le.mp (h w b)).2])
  have hd := Q.worstRisk_perturb (r := r) hl hj
    (fun w b => by linarith only [(abs_le.mp (h w b)).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem moving_worstRisk {T : ℕ → W → B → ℝ} {e : ℕ → ℝ}
    (ht : ∀ n, BoundedLoss (T n)) (hl : BoundedLoss L)
    (h : ∀ n w b, |T n w b - L w b| ≤ e n) (he : Tendsto e atTop (𝓝 0))
    (hp : Tendsto (fun n => (P n).worstRisk L) atTop (𝓝 r)) :
    Tendsto (fun n => (P n).worstRisk (T n)) atTop (𝓝 r) := by
  have hb (n) := abs_le.mp ((P n).worstRisk_stable (ht n) hl (h n))
  have hd := hp.sub he
  have hu := hp.add he
  rw [sub_zero] at hd
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd hu
    (fun n => by linarith only [(hb n).1]) (fun n => by linarith only [(hb n).2])

end Rati.SLT.LawFamily
