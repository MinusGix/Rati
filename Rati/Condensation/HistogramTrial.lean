/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramCharge

/-!
# Choosing a deterministic representative for a randomized competitor

For each input take a possible outcome minimizing the shared
charge plus the worst of the remaining three terms. The average
of that maximum will be controlled by sampling fluctuations.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E F X B : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F} {p : F → E}

theorem lift_surprise (push : ν.Push μ p) (y : E → X) (a : F) :
    surprise ν (y ∘ p) a = surprise μ y (p a) := by
  rw [surprise,surprise,push.mass]
  rfl

theorem lift_net (push : ν.Push μ p) (x : Bool → E → X) (g : E → F) (d : Bool → F → ℝ)
    (h : ∀ a, p (g a) = a) (a : E) :
    net ν (fun i => x i ∘ p) d (g a) = net μ x (fun i => d i ∘ g) a := by
  have j : reports (fun i => x i ∘ p) = reports x ∘ p := rfl
  simp only [net,j,lift_surprise push,h,Function.comp_apply]

theorem trial [Finite B] (push : ν.Push μ p) (x : Bool → E → X) (s : F → B)
    {d : Bool → F → ℝ} (pr : Private (fun i => x i ∘ p) s d) :
    ∃ r, Trial μ x B r ∧
      μ.p.expect r ≤ ν.H s + ν.p.expect (net ν (fun i => x i ∘ p) d) := by
  classical
  let := Fintype.ofFinite B
  let cost (a : F) := surprise ν s a + net ν (fun i => x i ∘ p) d a
  have pick (a : E) : ∃ b, p b = a ∧ ∀ c, p c = a → cost b ≤ cost c := by
    obtain ⟨b,h⟩ := push.surjective a
    let T := Finset.univ.filter (fun c => p c = a)
    obtain ⟨j,hj,l⟩ := Finset.exists_min_image T cost ⟨b,by simp [T,h]⟩
    exact ⟨j,(Finset.mem_filter.mp hj).2,fun c e => l c (by simp [T,e])⟩
  choose g actual cheap using pick
  refine ⟨cost ∘ g,⟨s ∘ g,?_⟩,?_⟩
  · intro A _ ρ z m hm part
    have q : Private x (s ∘ g) (fun i => d i ∘ g) := by
      intro D _ τ v i
      have e : (x i ∘ p) ∘ g ∘ v = x i ∘ v := by funext a; simp [actual]
      have t := pr τ (g ∘ v) i
      rw [e] at t
      exact t
    have bound := local_price x (s ∘ g) (surprise ν s ∘ g) _
      part hm (ρ.reference_entropy (s ∘ g ∘ z) (ν.mass s) (ν.mass_nonneg _)
        (fun _ => ν.mass_pos s _) (ν.mass_sum s).le).1 q
    refine bound.trans_eq (congrArg (· - log m) (expect_congr _ (fun a => ?_)))
    exact congrArg (surprise ν s (g (z a)) + ·) (lift_net push x g d actual (z a)).symm
  have h : μ.p.expect (cost ∘ g) = ν.p.expect (fun a => cost (g (p a))) :=
    (push.expect (cost ∘ g)).symm
  rw [h]
  refine (ν.p.expect_mono (fun a => cheap (p a) a rfl)).trans_eq ?_
  rw [show cost = fun a => surprise ν s a + net ν (fun i => x i ∘ p) d a from rfl,
    expect_add,average_surprise]

end Rati.Condensation.TwoReader.Histogram
