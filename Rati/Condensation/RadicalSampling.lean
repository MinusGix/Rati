/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GridRate
import Rati.Condensation.RadicalGrid

/-!
# Any finite common law that samples an iterated square root of a half
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal BitPoly

variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D] {τ : Law Bool}
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ}
    {N k m a : ℕ}

/-- Compose a block sampler with a uniform draw. -/
theorem _root_.Rati.Condensation.Law.DrawsUniform.from_draw
    (h : μ.DrawsUniform N) {f : (Fin k → J) → E} (g : (σ.iid k).Push μ f) (p : 0 < k) :
    σ.DrawsUniform N := by
  obtain ⟨n,l,q,u⟩ := h
  let y := q ∘ word n f ∘ (Law.flatten J n k).symm
  refine ⟨n*k,Nat.mul_pos l p,y,fun i => ?_⟩
  have e : y ∘ Law.flatten J n k = q ∘ word n f := by funext w; simp [y]
  rw [← (σ.iid_groups n k).mass y i,e,(g.iid n).mass,u]

/-- A single exact draw of the bit suffices for seeds of optimal
order for every finite target over its ring. -/
theorem radical_short (e : τ.p true ^ (2 ^ a) = 1 / 2)
    {f : (Fin k → J) → Bool} (g : (σ.iid k).Push τ f) (p : 0 < k)
    {κ : Law D} (w : ∀ d, Value (τ.p true) (κ.p d)) : ShortSeeds σ κ := by
  have l : 0 < 2 ^ a := by positivity
  have z : Polynomial.aeval (τ.p true) (radical 2 (2 ^ a)) = 0 :=
    radical_root Nat.prime_two (by simpa using e)
  have h := (radical_passes Nat.prime_two l).mpr ⟨rfl,a,rfl⟩
  obtain ⟨m,q,v⟩ := (finite_draw_iff (radical_irreducible Nat.prime_two l) z
    h.left h.right κ).mpr (fun d => (w d).positive (κ.p.nonneg d) (half_unique l e))
  exact (grid_short ((radical_grid e).from_draw g) ((half_draw l e).from_draw g p)).draw v

/-- With direct price zero, sampling just one suitable irrational
bit suffices to supply every row over its value ring at positive rate. -/
theorem radical_sampling (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (v : directPrice μ x K = 0)
    (e : τ.p true ^ (2 ^ a) = 1 / 2)
    {f : (Fin k → J) → Bool} (g : (σ.iid k).Push τ f) (p : 0 < k)
    (w : ∀ i y, Value (τ.p true) (K i y)) :
    FreeFraction (ExactCode μ x K) := by
  have l : 0 < 2 ^ a := by positivity
  have z : Polynomial.aeval (τ.p true) (radical 2 (2 ^ a)) = 0 :=
    radical_root Nat.prime_two (by simpa using e)
  have h := (radical_passes Nat.prime_two l).mpr ⟨rfl,a,rfl⟩
  obtain ⟨m,b⟩ := positive_rows (K := K) τ (radical_irreducible Nat.prime_two l) z
    h.left h.right (fun i y => (w i y).positive ((K i).nonneg y) (half_unique l e))
  exact grid_sampling u read common v ((radical_grid e).from_draw g)
    ((half_draw l e).from_draw g p) b

end Rati.Condensation.TwoReader.Experiment
