/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingMean
import Rati.Condensation.FittingSupport
import Rati.Condensation.FittingEnvelope
import Rati.Condensation.LogarithmicArchive

/-!
# The unrestricted fitting error is uniformly smaller than square-root order

Fix the visible alphabet and the two reports. For any positive
coefficient of the square-root term, the same additive constant
works for all source laws, supports and hidden refinements.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Filter Topology Fitting

variable {E X : Type} {ε : ℝ}

theorem uniform_rate [Finite E] (x : Bool → E → X) (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] {F : Type} [Fintype F]
      (ν : Law F) (p : F → E),
      let y := fun i => x i ∘ p
      (ν.iid n).p.expect (benchmark y) ≤ n * singleRate ν y + ε * √(n:ℝ) + C := by
  classical
  let _ := Fintype.ofFinite E
  obtain ⟨C,b,h⟩ := uniform_empirical (rate_envelope x) (support_tangent x) e
  refine ⟨C,b,?_⟩
  intro n _ F _ ν p y
  obtain ⟨σ,t⟩ := approximate ν p
  let P := ν.p.map p
  have u : ν.mass p = P.prob := by
    funext z
    simp [P,Law.mass,ProbDist.map_apply]
  have m : Tendsto (fun j => rate x (σ j).p) atTop (𝓝 (singleRate ν y)) := by
    rw [← rate_mass x ν p u]
    exact (rate_envelope x).limit (fun i => by rw [← u]; exact t i)
  have l : Tendsto (fun j => ((σ j).iid n).p.expect (benchmark x))
      atTop (𝓝 ((ν.iid n).p.expect (benchmark y))) := by
    simpa only [comp_def,benchmark_map,y] using expect_limit t n (benchmark x)
  exact le_of_tendsto_of_tendsto l (((m.const_mul (n:ℝ)).add_const _).add_const _)
    (Eventually.of_forall fun j => h (σ j) n)

end Rati.Condensation.TwoReader.Histogram
