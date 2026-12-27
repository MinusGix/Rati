/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.UniformLabels
import Rati.Condensation.SharedZero

/-!
# Literal zero cost over a uniform common part

A perfect source with q equally likely common values allows
a requested experiment at zero cost for some nonempty test
if and only if it preserves exactly the common information and
its output probabilities have denominator a power of q.
In that case a fixed positive fraction works.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}
    {m : ℕ}

/-- Even one position forces integral counts on the common word. -/
theorem ExactCodeOn.uniform_zero {h : ν.Push (μ.iid n) z} (a : ExactCodeOn h y K r 0)
    (k : 1 ≤ r) (l : 0 < n) (u : μ.Push σ j) (b : σ.IsUniform)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    directPrice μ x K = 0 ∧ HasDenominator (Fintype.card J ^ n) (K.marginal μ.p) := by
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  refine ⟨a.shared_zero k l read common f same,?_⟩
  have w := a.labelMap g u (fun i _ _ t => funext fun k => read i (congrFun (f i t) k))
    (by rwa [info_words,common] at same)
  intro d
  rw [g.marginal]
  exact w.denominator b k l d

theorem uniform_zero (u : μ.Push σ j) (b : σ.IsUniform)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (e : directPrice μ x K = 0)
    (d : HasDenominator (Fintype.card J ^ (m + 1)) (K.marginal μ.p))
    (l : r ≤ n) (c : n.choose r * (Fintype.card J ^ m) ^ r < 2 ^ (n - r)) :
    ExactCode μ x K n r 0 := by
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  have s := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp e).2
  have w := (ρ.given_zero_iff _ _).mp ((fact_decisions j g).mp s).1
  have h : HasDenominator (Fintype.card J ^ (m + 1)) (ρ.mass t) := by
    intro y
    rw [← g.marginal]
    exact d y
  exact exact_on_id.mp ((labelMap_iff g u s read common
    (fun _ _ _ e => e) le_rfl).mpr (uniform_labels (g.comp u) b w h l c))

theorem uniform_free (u : μ.Push σ j) (b : σ.IsUniform)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (e : directPrice μ x K = 0)
    (d : HasDenominator (Fintype.card J ^ (m + 1)) (K.marginal μ.p)) :
    FreeFraction (ExactCode μ x K) := by
  obtain ⟨L,p,w⟩ := SubsetSums.length (Fintype.card J ^ m)
  exact ⟨L,p,fun _ r k v => uniform_zero u b read common e d
    ((Nat.le_mul_of_pos_left r p).trans v) (SubsetSums.size p w k v)⟩

theorem uniform_one_iff (u : μ.Push σ j) (b : σ.IsUniform)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    (∃ n : ℕ, 0 < n ∧ ExactCode μ x K n 1 0) ↔
      directPrice μ x K = 0 ∧ ∃ m : ℕ, HasDenominator (Fintype.card J ^ (m + 1))
        (K.marginal μ.p) := by
  constructor
  · rintro ⟨n,l,a⟩
    obtain ⟨e,d⟩ := (exact_on_id.mpr a).uniform_zero le_rfl l u b read common
      (fun _ _ _ e => e) le_rfl
    exact ⟨e,n-1,by rwa [Nat.sub_add_cancel l]⟩
  rintro ⟨e,m,d⟩
  exact (uniform_free u b read common e d).one

theorem uniform_free_iff (u : μ.Push σ j) (b : σ.IsUniform)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ (∃ n : ℕ, 0 < n ∧ ExactCode μ x K n 1 0) := by
  refine ⟨FreeFraction.one,fun a => ?_⟩
  obtain ⟨e,m,d⟩ := (uniform_one_iff u b read common).mp a
  exact uniform_free u b read common e d

theorem refined_free_iff {A B : ℕ → Type} [∀ n, Fintype (A n)] {ρ : ∀ n, Law (A n)}
    {p : ∀ n, A n → Fin n → E} {w : ∀ n, (ρ n).Push (μ.iid n) (p n)}
    {v : ∀ n, Bool → A n → B n}
    (reads : ∀ n i, FactorsThrough (words n x i ∘ p n) (v n i))
    (same : ∀ n, info (ρ n) (v n) ≤ info (μ.iid n) (words n x))
    (u : μ.Push σ j) (b : σ.IsUniform)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    FreeFraction (fun n => ExactCodeOn (w n) (v n) K) ↔ FreeFraction (ExactCode μ x K) := by
  constructor
  · intro h
    obtain ⟨n,l,a⟩ := h.one
    obtain ⟨e,d⟩ := a.uniform_zero le_rfl l u b read common (reads n) (same n)
    exact uniform_free (m := n-1) u b read common e (by rwa [Nat.sub_add_cancel l])
  rintro ⟨L,l,a⟩
  exact ⟨L,l,fun n r k m => (a n r k m).refine (w n) (reads n) (same n)⟩

theorem masked_free_iff {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n))
    (u : μ.Push σ j) (b : σ.IsUniform)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    FreeFraction (fun n => ExactCodeOn ((μ.iid n).prod_fst ((α n).prod (β n)))
      (masked (words n x)) K) ↔ FreeFraction (ExactCode μ x K) :=
  refined_free_iff (fun _ _ _ _ e => congrArg Prod.fst e)
    (fun _ => (info_masked _ _ _ _).le) u b read common

end Rati.Condensation.TwoReader.Experiment
