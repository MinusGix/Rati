/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeedbackComparison

/-! # Composing one-step simulations on binary histories

The simulator of the next action may depend on both the real and
the simulated prefix. The same kernel must work for every hidden
state. The space of hidden states need not be finite.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning

variable {Θ : Type*} {n : ℕ}

/-- Simulate a prefix and use both prefixes to simulate the last bit. -/
def extendKernel (G : Channel (Row n) (Row n) ℝ)
    (F : Row n → Row n → Channel Bool Bool ℝ) : Channel (Row (n + 1)) (Row (n + 1)) ℝ where
  kernel x :=
    let a := initial (Nat.le_succ n) x
    { prob := fun y =>
        let b := initial (Nat.le_succ n) y
        G a b * F a b (x (Fin.last n)) (y (Fin.last n))
      nonneg := fun _ => mul_nonneg ((G _).nonneg _) ((F _ _ _).nonneg _)
      sum_eq_one := by
        rw [sum_follow]
        simp only [initial_follow]
        simp only [follow, Fin.snoc_last, ← mul_add,
          ← Fintype.sum_bool (F _ _ _).prob, ProbDist.sum_eq_one, mul_one] }

theorem extendKernel_follow (G : Channel (Row n) (Row n) ℝ)
    (F : Row n → Row n → Channel Bool Bool ℝ) (a b : Row n) (c d : Bool) :
    extendKernel G F (follow a c) (follow b d) = G a b * F a b c d := by
  simp only [extendKernel, initial_follow]
  simp only [follow, Fin.snoc_last]

variable {K L : ∀ n, Channel Θ (Row n) ℝ}
  {P Q : ∀ n, Row n → Channel Θ Bool ℝ}

def HasSteps (K : ∀ n, Channel Θ (Row n) ℝ) (P : ∀ n, Row n → Channel Θ Bool ℝ) :=
  ∀ n θ a c, K (n+1) θ (follow a c) = K n θ a * P n a θ c

theorem simulate_step (hp : HasSteps K P) (hq : HasSteps L Q)
    (h : (K n).BlackwellDominates (L n))
    (hs : ∀ a b, (P n a).BlackwellDominates (Q n b)) :
    (K (n + 1)).BlackwellDominates (L (n + 1)) := by
  obtain ⟨G, hg⟩ := h
  choose F hf using hs
  refine ⟨extendKernel G F, ?_⟩
  ext θ y
  obtain ⟨⟨d, b⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective y
  change _ = L (n + 1) θ (follow b d)
  rw [hq, ← hg, Channel.comp_apply, Channel.comp_apply, sum_follow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ * (extendKernel G F (follow a true) (follow b d)) +
    _ * (extendKernel G F (follow a false) (follow b d)) = _
  rw [hp, hp, extendKernel_follow, extendKernel_follow, ← hf a b, Channel.comp_apply,
    Fintype.sum_bool]
  ring

theorem simulate_steps (hp : HasSteps K P) (hq : HasSteps L Q)
    (hs : ∀ n a b, (P n a).BlackwellDominates (Q n b)) (n : ℕ) :
    (K n).BlackwellDominates (L n) := by
  induction n with
  | zero =>
    refine ⟨Channel.id, ?_⟩
    rw [Channel.id_comp]
    ext θ a
    have h (D : ProbDist (Row 0) ℝ) : D a = 1 := by
      have hd := D.sum_eq_one
      rw [Fintype.sum_unique] at hd
      exact (congrArg D.prob (Subsingleton.elim a _)).trans hd
    exact (h _).trans (h _).symm
  | succ n ih => exact simulate_step hp hq ih (hs n)

end Rati.SLT.BinaryEvidence
