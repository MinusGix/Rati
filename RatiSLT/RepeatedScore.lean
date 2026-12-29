/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductScore
import Rati.Learning.PanelEstimator

/-! # Quadratic likelihood approximations for panels

Sample independently from each type of person with any
prescribed multiplicity. The budget is the sum of the
individual budgets weighted by the sample counts.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)]
    {P : ∀ i, unitInterval → ProbDist (Y i) ℝ} {Z : ∀ i, Y i → ℝ} {J H : I → ℝ}
open Experiments.Panels

theorem QuadraticScore.iid {A : Type*} [Fintype A]
    {Q : unitInterval → ProbDist A ℝ} {g : A → ℝ} {j b : ℝ}
    (h : QuadraticScore Q g j b) (m : ℕ) :
    QuadraticScore (fun v => (Q v).iid m) (fun x => ∑ i, g (x i))
      (m * j) (m * b) := by
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ProbDist.iid] using
    QuadraticScore.pi (Y := fun _ : Fin m => A) (P := fun _ => Q) (Z := fun _ => g)
      (J := fun _ => j) (H := fun _ => b) (fun _ => h)

theorem QuadraticScore.panel (h : ∀ i, QuadraticScore (P i) (Z i) (J i) (H i))
    (N : I → ℕ) :
    QuadraticScore (joint N P) (total N (fun a => Z a.1 a.2))
      (∑ i, N i * J i) (∑ i, N i * H i) :=
  QuadraticScore.pi (P := fun i v => (P i v).iid (N i))
    (Z := fun i x => ∑ j, Z i (x j)) (J := fun i => N i * J i) (H := fun i => N i * H i)
    (fun i => (h i).iid (N i))

theorem QuadraticScore.congr {A : Type*} [Fintype A]
    {Q Q' : unitInterval → ProbDist A ℝ} {g : A → ℝ} {j b : ℝ}
    (h : QuadraticScore Q g j b) (he : ∀ v, Q' v = Q v) : QuadraticScore Q' g j b := by
  rwa [funext he]

end Rati.SLT.Switch
