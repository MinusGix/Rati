/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LetterEstimates
import Rati.Condensation.LetterBudget
import Rati.Condensation.ConjugateGrid

/-!
# The input and the uniform index are both short

The auxiliary index can have any type of the specified size. This
allows different alphabets for different branches of a selector.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open Consensus (Weights ProductGrid)
variable {E D J : Type} [Fintype E] [Fintype D] [Fintype J] {σ : Law E} {κ : Law D} {ρ : J → Law D}
    {N m n r b t : ℕ}

def Tables (σ : Law E) (κ : Law D) (n r m N b : ℕ) : Prop :=
  ∀ {Z : Type} [Fintype Z] {α : Law Z}, α.IsUniform → Fintype.card Z = N^b →
    ∃ f : (Fin m → E) → Z → Fin n → D, Plan σ κ α r r f

def ShortTables (σ : Law E) (κ : Law D) (N : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
    ∃ m b : ℕ, ((m+b : ℕ) : ℝ) ≤ A * inspectionSize n r ∧ Tables σ κ n r m N b

theorem precision (a : 1 < N) :
    ∃ L : ℕ, 0 < L ∧ ∀ t : ℕ, 1 / (2:ℝ)^(L*t) ≤ tolerance N t := by
  obtain ⟨L,c⟩ := pow_unbounded_of_one_lt ((N:ℝ)^6) (by norm_num : (1:ℝ) < 2)
  refine ⟨L+1,Nat.succ_pos _,fun t => ?_⟩
  have := Nat.zero_lt_of_lt a
  rw [tolerance,pow_mul,pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity)
      (c.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ _))) _)

theorem batches (a : 1 < N) (y : ProductGrid σ κ ρ N) :
    ∃ M : ℕ, 0 < M ∧ ∀ t : ℕ, 0 < t → ∃ m ≤ M*t, ∃ w : (Fin m → E) → J → ℝ,
      Estimates σ κ ρ N t t t (M*t) w := by
  obtain ⟨L,h,p⟩ := precision a
  obtain ⟨C,c⟩ := y
  refine ⟨C*L+6,by omega,fun t e => ?_⟩
  obtain ⟨m,z,w,u,g⟩ := c (L*t) (Nat.mul_pos h e)
  have d : C*(L*t) ≤ (C*L+6)*t := by rw [← mul_assoc,add_mul]; omega
  have f : t ≤ L*t := Nat.le_mul_of_pos_left _ h
  refine ⟨m,z.trans d,w,u,fun j l q => ?_⟩
  obtain ⟨v,r,b,o⟩ := g j (l.trans f) q
  exact ⟨v,fun x => (r x).mono d,fun x => (b x).trans (p t),o.mono (Nat.succ_le_succ f)⟩

theorem short (a : 1 < N) (y : ProductGrid σ κ ρ N) : ShortTables σ κ N := by
  let := κ.nonempty
  obtain ⟨A,p,f⟩ := budget_size ρ a
  obtain ⟨M,g,d⟩ := batches a y
  refine ⟨((M:ℝ) + (M + 6 : ℝ)) * A,by positivity,fun {n r} l u => ?_⟩
  obtain ⟨t,c,e⟩ := f l u
  obtain ⟨m,z,w,v⟩ := d t e.pos
  let b := (M+6)*t
  have h : M*t ≤ b := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have j : 6*t ≤ b := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  let F : Frame D n (n * Fintype.card D) :=
    ⟨Classical.choice κ.nonempty,(Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin D)).trans
      finProdFinEquiv⟩
  have k : r ≤ t := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans e.order
  refine ⟨m,b,?_,fun {Z} _ {α} hα card => ?_⟩
  · rw [mul_assoc]
    exact le_trans (Nat.cast_le.mpr (Nat.add_le_add z (le_refl b)))
      (by
        unfold b
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,← add_mul]
        exact mul_le_mul_of_nonneg_left c (by positivity))
  have q : Estimates σ κ ρ N t r (r * Fintype.card D) b w := by
    refine ⟨v.law,fun i a x => ?_⟩
    obtain ⟨y,r,l,p⟩ := v.product i (a.trans e.order) x
    exact ⟨y,fun x => (r x).mono h,l,p.mono (Nat.succ_le_succ k)⟩
  exact q.plan F e j hα card rfl

end Rati.Condensation.Law.Marginal.Table
