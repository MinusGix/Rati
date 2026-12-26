/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MixtureEntropy
import Rati.Condensation.Translation
import Rati.Condensation.ReferenceEntropy

/-!
# Averaging an entropy inequality and all of its equality cases
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {K E X B : Type} [Fintype K] [Fintype E] {A : K → Type} [∀ k, Fintype (A k)]
    (w : Law K) (ν : ∀ k, Law (A k)) (μ : Law E) (z : E → X) (q : E → B)

/-- The law on each fibre is the posterior at its label, even after
forgetting the original representation of the label or the outcome. -/
theorem posterior_compound {p : (Σ k, A k) → E} (h : (w.compound ν).Push μ p)
    (same : ∀ a b, q (p a) = q (p b) ↔ a.1 = b.1) (a : Σ k, A k) :
    μ.posterior z q (q (p a)) = (ν a.1).mass (fun v => z (p ⟨a.1,v⟩)) := by
  funext x
  have den : μ.mass q (q (p a)) = w.p a.1 := by
    rw [← h.mass,← w.compound_fst ν a.1]
    apply Finset.sum_congr rfl
    intro b _
    have hq := same b a
    simp only [Function.comp_apply]
    split <;> split <;> grind
  have num : μ.mass (fun v => (z v,q v)) (x,q (p a)) =
      w.p a.1 * (ν a.1).mass (fun v => z (p ⟨a.1,v⟩)) x := by
    rw [← h.mass]
    refine Eq.trans ?_ (w.compound_pair ν (z ∘ p) x a.1)
    apply Finset.sum_congr rfl
    intro b _
    have hq := same b a
    simp only [Function.comp_apply]
    split <;> split <;> grind
  rw [posterior,num,den,mul_div_cancel_left₀ _ (w.pos _).ne']

/-- A pointwise upper bound on entropy can be averaged over any
auxiliary. The equality statement retains every positive label. -/
theorem conditional_bound {Y : Type} (x y : E → Y) (c : ℝ) (f : X → ℝ)
    (P : (X → ℝ) → Prop)
    (bound : ∀ {F : Type} [Fintype F] (ρ : Law F) (r : F → E),
      let rhs := c * (ρ.H (x ∘ r) + ρ.H (y ∘ r)) + ρ.p.expect (f ∘ (z ∘ r))
      ρ.H (z ∘ r) ≤ rhs ∧ (ρ.H (z ∘ r) = rhs ↔ P (ρ.mass (z ∘ r)))) :
    let rhs := c * (μ.given x q + μ.given y q) + μ.p.expect (f ∘ z)
    μ.given z q ≤ rhs ∧ (μ.given z q = rhs ↔ ∀ a, P (μ.posterior z q (q a))) := by
  obtain ⟨K,_,τ,A,_,σ,p,h,same,split⟩ := μ.decompose q
  let r := fun k (u : A k) => p ⟨k,u⟩
  let left := fun k => (σ k).H (z ∘ r k)
  let right := fun k => c * ((σ k).H (x ∘ r k) + (σ k).H (y ∘ r k)) +
    (σ k).p.expect (f ∘ (z ∘ r k))
  have avg : τ.p.expect right = c * (μ.given x q + μ.given y q) + μ.p.expect (f ∘ z) := by
    rw [split,split,← (τ.compound_mixture σ h) (f ∘ z)]
    unfold right
    rw [ProbDist.expect_add,ProbDist.expect_const_mul,ProbDist.expect_add]
    rfl
  have le : ∀ k, left k ≤ right k := fun k => (bound (σ k) (r k)).1
  have lhs : μ.given z q = τ.p.expect left := split z
  refine ⟨lhs.trans_le ((τ.p.expect_mono le).trans_eq avg),?_,?_⟩
  · intro d a
    obtain ⟨u,rfl⟩ := h.surjective a
    rw [τ.posterior_compound σ μ z q h same u]
    exact (bound (σ u.1) (r u.1)).2.mp
      (τ.expect_tight le (lhs.symm.trans (d.trans avg.symm)) _)
  intro all
  have point : left = right := by
    funext k
    apply (bound (σ k) (r k)).2.mpr
    obtain ⟨u⟩ := (σ k).nonempty
    have ok := all (p ⟨k,u⟩)
    rw [τ.posterior_compound σ μ z q h same] at ok
    exact ok
  exact lhs.trans ((congrArg τ.p.expect point).trans avg)

end Rati.Condensation.Law
