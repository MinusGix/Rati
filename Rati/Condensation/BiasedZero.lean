/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SharedZero
import Rati.Condensation.RowBound
import Rati.Condensation.TagCopy

/-!
# Literal zero cost on a biased shared bit

With a rational nonuniform shared bit a fixed observation
either works at zero cost on the whole word for every length,
or has bounded inspection order at zero cost.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}
    {W : J → ℕ} {N b : ℕ} {a : J}

/-- Unless the whole observation already has a free one-letter
code, there is a finite ceiling on the inspection order. One
ceiling works for all lengths and all permitted refinements. -/
theorem bounded_zero (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (m : ∀ y, (W y : ℝ) = N * σ.p y)
    (o : Nat.Coprime b (W a)) (v : ∀ y, y ≠ a → b ∣ W y) (c : 1 < b)
    (no : ¬ ExactCode μ x K 1 1 0) :
    ∃ R : ℕ, ∀ {n r : ℕ}, 0 < n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        {h : ν.Push (μ.iid n) z} {y : Bool → F → Y},
      (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
      info ν y ≤ info (μ.iid n) (words n x) → ExactCodeOn h y K r 0 → r ≤ R := by
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  by_cases e : FactorsThrough t (j ∘ p)
  · refine ⟨0,fun {n r} l {F Y} _ {ν z h y} f s a => le_of_not_gt fun k => ?_⟩
    have d := a.shared_zero k l read common f s
    rw [direct_observe,price,(ρ.given_zero_iff t p).mpr
      (fun _ _ h => e (congrArg j h)),sub_zero] at d
    exact no ((exact_full_iff x g t zero_lt_one).mpr d.le)
  obtain ⟨R,w⟩ := LabelMap.bounded (ρ := ρ) e m o v c
  refine ⟨R,fun {n r} l {F Y} _ {ν z h y} f s a => w l ?_⟩
  exact a.labelMap g u (fun i _ _ t => funext fun k => read i (congrFun (f i t) k))
    (by rwa [info_words,common] at s)

/-- Arbitrarily high orders, a positive fraction, and the entire
word at every length all have the same zero-price test. -/
theorem bounded_orders_iff (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (m : ∀ y, (W y : ℝ) = N * σ.p y)
    (o : Nat.Coprime b (W a)) (v : ∀ y, y ≠ a → b ∣ W y) (c : 1 < b) :
    FreeOrders (ExactCode μ x K) ↔ ExactCode μ x K 1 1 0 := by
  refine ⟨fun p => ?_,fun e R =>
    ⟨R+1,R+1,by omega,Nat.lt_succ_self _,e.one_full _ _⟩⟩
  by_contra no
  obtain ⟨R,w⟩ := bounded_zero u read common m o v c no
  obtain ⟨n,r,l,k,g⟩ := p R
  exact k.not_ge (w l (fun _ _ _ e => e) le_rfl (exact_on_id.mpr g))

theorem biased_zero_iff {σ : Law Bool} {j : E → Bool} {a b : ℕ} {y : Bool}
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (i : 1 < b) (o : Nat.Coprime b a) (p : σ.p y = b / (a + b : ℝ)) :
    FreeOrders (ExactCode μ x K) ↔ ExactCode μ x K 1 1 0 := by
  obtain ⟨_,m,c,v,_⟩ := bit_weights i o p
  exact bounded_orders_iff u read common m c v i

end Rati.Condensation.TwoReader.Experiment
