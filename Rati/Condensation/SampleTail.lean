/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteSample
import Rati.Learning.MeanTail

/-!
# Exponential bounds for averages of independent draws

The second moment need only be bounded on the population. In particular
it may shrink with the error of a proposed decision.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E : Type} [Fintype E] (μ : Law E) (N : ℕ) [NeZero N]

theorem exponential_tail (f : E → ℝ) {θ m : ℝ} (ht : 0 ≤ θ)
    (bound : μ.p.expect (fun w => exp (θ * f w)) ≤ exp m) (r : ℝ) :
    (μ.iid N).chance (fun w => r ≤ (empirical w).expect f) ≤ exp (N * (m - θ*r)) :=
  μ.p.exponential_tail N f ht bound r

/-- Quadratic control of the exponential moment for small tilts. -/
theorem moment (f : E → ℝ) {θ u v : ℝ} (ht : 0 ≤ θ)
    (small : ∀ w, |θ * f w| ≤ 1)
    (first : μ.p.expect f ≤ u) (second : μ.p.expect (fun w => f w ^ 2) ≤ v) :
    μ.p.expect (fun w => exp (θ * f w)) ≤ exp (θ*u + θ^2*v) :=
  μ.p.moment f ht small first second

theorem mean_unit (p : ProbDist E ℝ) {f : E → ℝ} (h : ∀ w, |f w| ≤ 1) :
    |p.expect f| ≤ 1 :=
  ProbDist.mean_unit p h

theorem mean_upper {f : E → ℝ} (h : ∀ w, |f w| ≤ 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => r ≤ (empirical w).expect f - μ.p.expect f) ≤
      exp (-N * r^2 / 4) :=
  μ.p.mean_upper N h hr

theorem mean_tail {f : E → ℝ} (h : ∀ w, |f w| ≤ 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => r ≤ |(empirical w).expect f - μ.p.expect f|) ≤
      2 * exp (-N * r^2 / 4) :=
  μ.p.mean_tail N h hr

end Rati.Condensation.Law
