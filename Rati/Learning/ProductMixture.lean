/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProfileDecision
import Rati.Learning.BinaryMenu

/-!
# Simulating a different population after observing a product experiment

Keep each reply independently with probability t. Replace the rest
by fresh draws from their known background laws. This works with
different tables and channels at different positions.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

open ProbDist Panel.RandomReport

variable {Θ : Type*} [TopologicalSpace Θ] {M : Mixtures Θ}
    {Y U : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)]
    {N : ℕ → ℕ}

private theorem replace_bind {X : Type*} [Fintype X] [DecidableEq X] (p q : ProbDist X ℝ)
    (t : Icc (0 : ℝ) 1) :
    p.bind (fun x => ProbDist.mix t.val t.property.1 t.property.2 q (dirac x)) =
      ProbDist.mix t.val t.property.1 t.property.2 q p := by
  ext a
  have he := congrArg (fun r : ProbDist X ℝ => r a) (p.bind_dirac)
  simp only [bind_apply] at he
  simp only [bind_apply, mix_apply, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_eq_one, one_mul]
  congr 1
  simp_rw [mul_left_comm (p _) t.val]
  rw [← Finset.mul_sum, he]

theorem simulate_product {q : ∀ i, Fin (N i) → Θ → ProbDist (Y i) ℝ}
    (ha : ∀ i j a, M.Affine (fun x => q i j x a)) :
    SimulatesMix (A := fun i => Fin (N i) → Y i) (Y := fun i => Fin (N i) → Y i)
      (fun i x => ProbDist.pi fun j => q i j x) (fun i x => ProbDist.pi fun j => q i j x) M := by
  classical
  intro z t i
  let G (j : Fin (N i)) : Channel (Y i) (Y i) ℝ :=
    ⟨fun a => ProbDist.mix t.val t.property.1 t.property.2 (q i j z) (dirac a)⟩
  refine ⟨fun w => ProbDist.pi fun j => G j (w j), fun x => ?_⟩
  rw [pi_bind (fun j => q i j x) G]
  apply congrArg ProbDist.pi
  funext j
  exact (replace_bind (q i j x) (q i j z) t).trans
    (ProbDist.ext <| funext fun a => (ha i j a z x t.val t.property).symm)

theorem simulate_panel {p : Sequence Θ U}
    (ha : ∀ i a, M.Affine (fun x => p i x a)) (N : ℕ → ℕ) :
    SimulatesMix (BinaryLink.panel p N) (BinaryLink.panel p N) M :=
  simulate_product (q := fun i _ => p i) (fun i _ => ha i)

theorem affine_bind {X Z : Type*} [Fintype X] [Fintype Z] {p : Θ → ProbDist X ℝ}
    (ha : ∀ a, M.Affine (fun x => p x a)) (g : X → ProbDist Z ℝ) (b : Z) :
    M.Affine (fun x => (p x).bind g b) := by
  intro x y t ht
  simp only [bind_apply, fun a => ha a x y t ht, add_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.mul_sum]

theorem simulate_questions {p : Sequence Θ U} {J : ℕ → Type*}
    (ha : ∀ i a, M.Affine (fun x => p i x a))
    (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (b : ∀ i, J i → Channel (U i) Bool ℝ)
    (q : ∀ i, Fin (N i) → J i) :
    let Q : Sequence Θ (fun i => Fin (N i) → Y i) :=
      fun i x => BinaryLink.receive (K i) (q i) (fun j => (p i x).bind (b i j).kernel)
    SimulatesMix Q Q M :=
  simulate_product (N := N)
    (q := fun i j x => ((p i x).bind (b i (q i j)).kernel).bind (K i j).kernel)
    (fun i _ => affine_bind (affine_bind (ha i) _) _)

end Rati.Learning.Experiments
