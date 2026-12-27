/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordOrbit
import Rati.Condensation.SparsePosterior

/-!
# Mutual information inside one type

The likelihood ratio is constant at every realized pair of
words. Its logarithm is the mutual information exactly.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F A U Q : Type} [Fintype F] [Fintype A] {n : ℕ}
    {μ : Law F} {ν : Law A} {e : A → Fin n → F}

omit [Fintype F] in
theorem word_perm_eq (x : F → U) (σ : Shuffle n) (v w : Fin n → F) :
    word n x (v ∘ σ) = word n x (w ∘ σ) ↔ word n x v = word n x w := by
  change word n x v ∘ σ = word n x w ∘ σ ↔ _
  exact Function.Injective.eq_iff σ.surjective.injective_comp_right

namespace Slice

variable (p : (μ.iid n).Slice (counts n) ν e) (z : F → U) (q : F → Q)
include p

theorem type_ratio (a : A) :
    let y := word n z ∘ e
    let s := word n q ∘ e
    ν.mass (fun i => (y i, s i)) (y a, s a) =
      exp (ν.H y - ν.given y s) * ν.mass y (y a) * ν.mass s (s a) := by
  let y := word n z ∘ e
  let s := word n q ∘ e
  let pair := fun w => (word n z w,word n q w)
  have h (σ : Shuffle n) (v w) : pair (v ∘ σ) = pair (w ∘ σ) ↔ pair v = pair w := by
    simp [pair,word_perm_eq]
  have r : ν.mass (fun i => (y i, s i)) (y a, s a) = exp (-ν.H (fun i => (y i, s i))) :=
    p.flat pair h a
  dsimp only
  rw [r,p.flat _ (word_perm_eq z) a,p.flat _ (word_perm_eq q) a,← exp_add,← exp_add,given]
  congr 1
  unfold y s
  ring

theorem type_cap :
    let y := word n z ∘ e
    let s := word n q ∘ e
    ∀ u i, ν.mass (fun a => (y a, s a)) (u, s i) ≤
      exp (ν.H y - ν.given y s) * ν.mass y u * ν.mass s (s i) := by
  intro y s u i
  rcases (ν.mass_nonneg (fun a => (y a, s a)) (u, s i)).eq_or_lt with l|l
  · rw [← l]
    exact mul_nonneg (mul_nonneg (exp_pos _).le (ν.mass_nonneg _ _)) (ν.mass_nonneg _ _)
  obtain ⟨a,h⟩ := (ν.mass_pos_iff _ _).mp l
  obtain ⟨x,t⟩ := Prod.mk.inj h
  rw [← x,← t]
  exact (p.type_ratio z q a).le

end Slice

end Rati.Condensation.Law
