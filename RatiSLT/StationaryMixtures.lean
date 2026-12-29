/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RecordLength
import RatiSLT.ExperimentMixture

/-! # Mixing a stationary law once per person

The law at each parameter can be any stationary source.
The parameter is then drawn once for the whole record.
The reference consists of independent observations.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory RecordKL

variable {W E : Type*} [MeasurableSpace W] [Fintype E]
    {F : (n : ℕ) → LawFamily W (Fin n → E)} {p : ProbDist E ℝ}
    (μ : Measure W) [IsProbabilityMeasure μ]

theorem stationary_average (h : ∀ x, Stationary (fun n => (F n).law x)) :
    Stationary (fun n => (F n).average μ) := by
  constructor
  · intro n w
    simp only [average_apply]
    rw [← integral_finsetSum _ (fun a _ => (F (n + 1)).integrable μ (prepend a w))]
    exact integral_congr_ae (.of_forall fun x => (h x).left n w)
  intro n w
  simp only [average_apply]
  rw [← integral_finsetSum _ (fun a _ => (F (n + 1)).integrable μ (append w a))]
  exact integral_congr_ae (.of_forall fun x => (h x).right n w)

theorem longer_record_kl {i j m k : ℕ}
    (h : ∀ x, Stationary (fun n => (F n).law x)) (hp : ∀ a, 0 < p a)
    (hij : i ≤ j) (he : m * i = k * j) :
    (m : ℝ) * klDiv ((F i).average μ) (p.iid i) ≤
      (k : ℝ) * klDiv ((F j).average μ) (p.iid j) :=
  (stationary_average μ h).allocate hp hij he

end Rati.SLT.LawFamily
