/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.MeanObservation
import Rati.Condensation.CoalitionCost
import Rati.Condensation.SmallReadout

/-!
# Deterministic realization at each positive length

The public file depends only on the input word. Each coalition
pays at most its own one-letter cost times the length plus a
logarithmic fee. The decoder may randomize after seeing the file
and a uniform independent index.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F B X D : Type} [Fintype E] [Fintype F] [Fintype B] [Fintype D]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v t : ℝ}

abbrev PublicTable (E B : Type) (n : ℕ) :=
  (Fin n → E) → (Fin n → B) ⊕ (Fin n → E)

theorem deterministic_accounts (x : Bool → E → X) (h : ν.Push μ p)
    (q : F → B) (d : (h.observe q).BlackwellDominates K) (n : ℕ) [NeZero n] :
    ∃ f : PublicTable E B n, ((μ.iid n).push_id.withIndex f).BlackwellDominates K ∧
      ∀ i, account (sharedCosts (μ.iid n) (words n x) f) i ≤ n * costs x h q i +
        (Law.overhead (Fintype.card F) (Fintype.card B) n +
          announcementCost 2 (Fintype.card E) (Fintype.card D)) := by
  obtain ⟨f,b,c,e⟩ := (iid_mean μ n).publish h q (X := fun _ => X) x d
  rw [Fintype.card_bool] at b
  have l (j) : (μ.iid n).given (words n x j) f ≤ n * ν.given (x j ∘ p) q := c j
  have a (j) : (μ.iid n).H (words n x j) = n * μ.H (x j) := μ.iid_H n (x j)
  refine ⟨f,e,fun i => ?_⟩
  rw [account_shared]
  cases i with
  | none =>
    simp only [costs,reports_words]
    linarith only [b,l false,l true]
  | some j =>
    simp only [costs,a]
    linarith only [b,l j]

def publicationCost (N d n : ℕ) :=
  Law.overhead (supportSize N d) (N*d+2) n + announcementCost 2 N d

theorem Dominated.table [Nonempty D] (r : Dominated μ x K v) (n : ℕ) [NeZero n] :
    ∃ f : PublicTable E (Alphabet E D) n,
      objective (μ.iid n) (words n x) f ≤ n * v +
        publicationCost (Fintype.card E) (Fintype.card D) n ∧
      ((μ.iid n).push_id.withIndex f).BlackwellDominates K := by
  obtain ⟨A,_,ρ,y,q,h,g,u,c,k⟩ := r.small
  obtain ⟨f,l,a⟩ := deterministic_accounts x h q (K := K)
    ⟨_,(h.observe_map q g).trans k⟩ n
  refine ⟨f,account_le.mp (fun i => (a i).trans ?_),l⟩
  refine add_le_add (mul_le_mul_of_nonneg_left ((costs_le h q).mpr c i)
    (Nat.cast_nonneg n)) (add_le_add ?_ le_rfl)
  simp only [Law.overhead,Alphabet,Fintype.card_fin]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u)
    (log_nonneg (by simp))) le_rfl

end Rati.Condensation.TwoReader.Experiment
