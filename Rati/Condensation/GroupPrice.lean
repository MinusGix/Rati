/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExperimentPrice
import Rati.Condensation.HiddenList

/-!
# The entropy cost of keeping the active choice private
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X F B D : Type} [Fintype E] [Fintype F]
  {μ : Law E} {ν : Law F} {p : F → E} (x : Bool → E → X)
  (h : ν.Push μ p) (q : F → B)
  {L J A : Type} [Fintype L] [Fintype J] [Fintype A]
  (τ : Law J) {ρ : Law L} {v : L → J → E} (w : ∀ j, ρ.Push μ (fun a => v a j))
  (s : L → A) (g : ∀ {T : Type} (f : E → T) (j),
    ρ.given (fun a => f (v a j)) s = ν.given (f ∘ p) q)
  {l k : ℕ} [NeZero k] {b : (Fin k → (Fin l → L) × J) → Fin k → Fin l → A}
  (c : ((ρ.iid l).prod τ).LetterCover (Group.state v l) (Group.signals s l) k b)

include w in
theorem grouped_push (k l : ℕ) :
    (((ρ.iid l).prod τ).iid k).Push (μ.iid (k * l)) (grouped (Group.row v l) k) :=
  ((Group.row_push τ w).iid k).comp (μ.iid_groups k l)

include w c g in
/-- The two private reports pay at most the entropy of the
choice once per group. The shared rate has only cover overhead. -/
theorem grouped_bound :
    let u := grouped (Group.row v l) k
    let δ := overhead (Fintype.card ((Fin l → L) × J)) (Fintype.card (Fin l → A)) k
    objective (((ρ.iid l).prod τ).iid k) (fun i => words (k * l) x i ∘ u) b ≤
      (k * l:ℕ) * price x h q + (δ + 2 * (k * τ.H id)) := by
  let W := ((ρ.iid l).prod τ).iid k
  refine word_bound x h q (grouped_push τ w k l) b
    (mul_nonneg (Nat.cast_nonneg _) (τ.H_nonneg _)) ?_ ?_
  · have a := c.entropy
    have b' : ((ρ.iid l).prod τ).given (Group.state v l) (Group.signals s l) =
        τ.H id + l * ν.given p q := Group.state_given τ s l (g id)
    rw [Group.state_entropy τ w,b'] at a
    rw [Nat.cast_mul]
    exact a.trans_eq (by ring)
  intro i
  let y := word l (x i) ∘ Group.row v l
  have e : W.given (words (k * l) x i ∘ grouped (Group.row v l) k) b =
      W.given (word k y) b := by
    have r : words (k * l) x i ∘ grouped (Group.row v l) k = flatten X k l ∘ word k y := rfl
    rw [r,given,given]
    exact congrArg (· - W.H b) (W.H_congr (by simp))
  have a : Function.FactorsThrough y (Group.state v l) :=
    fun _ _ r => congrArg (word l (x i)) (congrArg Prod.fst r)
  refine e.trans_le ((c.private_le y a).trans ?_)
  have r : ((ρ.iid l).prod τ).given y (Group.signals s l) ≤
      τ.H id + l * ν.given (x i ∘ p) q := Group.row_given τ s l (x i) (g (x i))
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)).trans_eq (by ring)

end Rati.Condensation.TwoReader.Experiment
