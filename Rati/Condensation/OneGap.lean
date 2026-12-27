/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelRounding
import Rati.Condensation.BiasedZero

/-!
# An exponential lower bound from a single free inspection

A single free letter at a known length supplies the denominator
for all requested labels.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}
    {N m : ℕ} {v : ℝ}

/-- If one free inspection is possible at length m, then at any
length n the price is either zero or separated from zero by an
explicit amount. Only the common part must be rational. -/
theorem ExactCodeOn.one_gap {h : ν.Push (μ.iid n) z} (a : ExactCodeOn h y K r v)
    (l : 0 < m) (one : ExactCode μ x K m 1 0)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x))
    (s : HasDenominator N σ.p) (o : 0 < N) :
    ExactCode μ x K n r 0 ∨ 1 / (2 * (N : ℝ) ^ max n (m * r)) ≤ n * v := by
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  have d := (exact_on_id.mpr one).shared_zero le_rfl l read common
    (fun _ _ _ e => e) le_rfl
  have e := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp d).2
  have z' := (labelMap_iff g u e read common (fun _ _ _ e => e) le_rfl).mp
    (exact_on_id.mpr one)
  have s' := s
  choose W w using s'
  have s₀ := (z'.counts l le_rfl w).2
  have c : (N ^ m) ^ r ∣ N ^ max n (m*r) := by
    rw [← pow_mul]
    exact pow_dvd_pow N (le_max_right _ _)
  rw [← Nat.cast_pow]
  exact zero_or_gap g a u e read common f same s s₀
    (pow_dvd_pow N (le_max_left _ _)) c (by positivity)

/-- A nonuniform rational bit still costs something at every
finite length even when a positive fraction has exponentially
small cost. The lower bound also holds for private masks. -/
theorem biased_copy_gap {σ : Law Bool} {a b : ℕ} {u : Bool}
    {z : F → Fin n → Bool} {h : ν.Push (σ.iid n) z}
    (i : 1 < b) (o : Nat.Coprime b a) (p : σ.p u = b / (a + b : ℝ))
    (k : 2 ≤ r) (l : 2 ≤ n)
    (f : ∀ i, FactorsThrough z (y i))
    (same : info ν y ≤ n * σ.H id)
    (c : ExactCodeOn h y (withTag σ id σ) r v) :
    1 / (2 * (a + b : ℝ) ^ max n (2 * r)) ≤ n * v := by
  obtain ⟨W,w,_,_,_⟩ := bit_weights i o p
  have q : HasDenominator (a+b) σ.p := fun x => ⟨W x,w x⟩
  have e := (biased_copy_iff i o p (n := 2) le_rfl).mpr le_rfl
  have s : info ν y ≤ info (σ.iid n) (words n (fun _ => id)) := by
    rwa [info_words,both_info]
  have d := c.one_gap (by decide) e σ.push_id (fun _ _ _ a => a) (both_info σ) f s q
    (by omega)
  rw [Nat.cast_add] at d
  exact d.resolve_left (fun h => (by omega : ¬ r ≤ 1) ((biased_copy_iff i o p l).mp h))

open Filter in
/-- From pairs through a fixed positive fraction, the total
price of copying a rational nonuniform bit is exponential in -n.
The masks may be chosen separately at each length. -/
theorem biased_copy_price {σ : Law Bool} {a b : ℕ} {u : Bool}
    (i : 1 < b) (o : Nat.Coprime b a) (p : σ.p u = b / (a + b : ℝ)) :
    ∃ δ c A : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < c ∧ 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ δ * n →
        ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
        let C := ExactCodeOn ((σ.iid n).prod_fst (α.prod β))
          (masked (words n (fun _ => id))) (withTag σ id σ) r
        C (A * exp (-(c * n)) / n) ∧
          ∀ {v : ℝ}, C v → 1 / (2 * (a + b : ℝ) ^ n) ≤ n * v := by
  have d := (direct_congr σ (fun _ => id) (tag_decisions σ id σ).symm).trans
    (direct_shared (fun _ _ _ e => e) (both_info σ))
  have t : info σ (fun _ => id) ≠ 0 := by
    rw [both_info]
    intro h
    have g := (σ.H_eq_iff (f := fun _ => ()) (g := id) (fun _ _ _ => rfl)).mp
      ((σ.H_const ()).trans h.symm)
    exact Bool.false_ne_true (g (a := false) (b := true) rfl)
  obtain ⟨δ,c,A,b₁,_,b₂,b₃,w⟩ := fraction_upper ⟨d,fun h => (t h).elim⟩
  refine ⟨min δ (1/2),c,A,lt_min b₁ (by norm_num),min_le_right _ _,b₂,b₃,?_⟩
  filter_upwards [w] with n h
  intro r k l U V _ _ α β
  have e : 2*r ≤ n := by
    have p := l.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    exact_mod_cast (show 2*(r:ℝ) ≤ n by linarith only [p])
  have g := h r (l.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  have s := (info_masked (σ.iid n) (words n (fun _ => id)) α β).le
  have read (j) : FactorsThrough Prod.fst
      (masked (U := U) (V := V) (words n (fun _ => (id : Bool → Bool))) j) :=
    fun _ _ e => by
      have h := congrArg Prod.fst e
      exact h
  refine ⟨g.refine ((σ.iid n).prod_fst (α.prod β)) read s,?_⟩
  intro v z
  rw [info_words,both_info] at s
  have w := biased_copy_gap (h := (σ.iid n).prod_fst (α.prod β)) i o p k
    (by omega) read s z
  rwa [max_eq_left e] at w

end Rati.Condensation.TwoReader.Experiment
