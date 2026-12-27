/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockRate
import Rati.Condensation.PosteriorSimplex
import Rati.Condensation.LocalIndependence

/-!
# The entropy support inequality on the closed posterior simplex
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}

abbrev State := Bool × Bool

/-- Defect of the supporting plane at a single posterior. -/
def defect (q : State → ℝ) :=
  price p * (Weighted.entropy q (read false) + Weighted.entropy q (read true)) +
    (∑ x, q x * penalty p x) - Weighted.entropy q id

theorem continuous_defect : Continuous (defect p) := by
  have u : Continuous (fun q : State → ℝ => ∑ x, q x * penalty p x) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
  exact ((continuous_const.mul ((Weighted.continuous_entropy _).add
    (Weighted.continuous_entropy _))).add u).sub (Weighted.continuous_entropy _)

theorem defect_mass (ν : Law F) (x : F → State) :
    defect p (ν.mass x) =
      price p * (ν.H (read false ∘ x) + ν.H (read true ∘ x)) +
        ν.p.expect (penalty p ∘ x) - ν.H x := by
  have e {T : Type} (g : State → T) :=
    Weighted.entropy_eq (ρ := ν) (e := x) (w := ν.mass x) (fun _ => rfl) g
  rw [defect,e (read false),e (read true),e id,
    ν.group_on x Finset.univ (fun _ => Finset.mem_univ _) (penalty p)]
  rfl

theorem defect_zero {q : State → ℝ} (a : q ∈ Seed.weights State) :
    0 ≤ defect p q ∧ (defect p q = 0 ↔ ∃ b, q = (raised p b).p.prob) := by
  obtain ⟨F,j,σ,x,rfl⟩ := Seed.support a
  obtain ⟨l,e⟩ := support p σ (read false ∘ x) (read true ∘ x)
  rw [defect_mass]
  refine ⟨sub_nonneg.mpr l,?_⟩
  rw [sub_eq_zero,eq_comm]
  exact e.trans (exists_congr fun b => ⟨fun k => funext k,fun h => congrFun h⟩)

def single (ν : Law F) (z : F → State) (s : F → S) :=
  price p * (ν.given (read false ∘ z) s + ν.given (read true ∘ z) s) +
    ν.p.expect (penalty p ∘ z) - ν.given z s

theorem single_nonneg (ν : Law F) (x : F → State) (s : F → S) :
    0 ≤ single p ν x s :=
  sub_nonneg.mpr (support_given p ν x s).1

theorem single_eq (ν : Law F) (x : F → State) (s : F → S) :
    ν.p.expect (fun v => defect p (ν.posterior x s (s v))) = single p ν x s := by
  unfold defect single
  rw [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_add,ν.posterior_score x s (penalty p),
    ν.posterior_entropy x s (read false),ν.posterior_entropy x s (read true),
    ν.posterior_entropy x s id]
  rfl

end Rati.Condensation.NoisyParity.Words.Order
