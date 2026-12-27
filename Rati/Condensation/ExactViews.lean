/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ObservationPower
import Rati.Condensation.ProductView

/-!
# One message realizes the requested experiment on every small tuple

The decoded word may have global dependencies. Its selected letters
must run independent copies of the desired channel, and they must
suffice to simulate the original message for that tuple.
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

open Function Marginal

variable {E F S D : Type} [Fintype E] [Fintype F] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {k n r : ℕ} {z : F → Fin n → E}
    {s : F → S} {y : F → Fin n → D} {K : Channel E D ℝ}
    {j : Fin k → Fin n} {h : ν.Push (μ.iid n) z}

theorem select (h : ν.Push (μ.iid n) z) (p : Injective j) :
    ν.Push (μ.iid k) (view j ∘ z) :=
  h.comp (tensor_view (fun _ => μ) p)

structure ExactViews (h : ν.Push (μ.iid n) z) (s : F → S) (y : F → Fin n → D)
    (K : Channel E D ℝ) (r : ℕ) : Prop where
  read : FactorsThrough y s
  law : ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄ (p : Injective j), k ≤ r →
    (h.select p).observe (view j ∘ y) = K.power k
  recover : ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄ (p : Injective j), k ≤ r →
    (K.power k).BlackwellDominates ((h.select p).observe s)

theorem ExactViews.forward (a : h.ExactViews s y K r) (p : Injective j) (b : k ≤ r) :
    ((h.select p).observe s).BlackwellDominates (K.power k) := by
  have := ν.nonempty.map y
  obtain ⟨g,e⟩ := (factorsThrough_iff y).mp a.read
  rw [← a.law p b, e]
  exact ⟨_,(h.select p).observe_map s (view j ∘ g)⟩

theorem letter (h : ν.Push (μ.iid n) z) (i : Fin n) :
    ν.Push μ (fun a => z a i) := h.comp (μ.iid_at n i)

private theorem one_prod (f : Fin 1 → ℝ) : ∏ i, f i = f 0 := by
  simp

private theorem at_one (h : ν.Push (μ.iid n) z) (s : F → S) (i : Fin n)
    (p : Injective (fun _ : Fin 1 => i)) (x : E) :
    (h.select p).observe s (fun _ => x) = (h.letter i).observe s x := by
  ext a
  rw [observe_apply,observe_apply,iid_apply,one_prod]
  congr 1
  apply mass_congr
  intro u
  simp [view,funext_iff]

private def oneMap {A : Type} : A ≃ (Fin 1 → A) where
  toFun a := fun _ => a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i => congrArg f (Subsingleton.elim 0 i)

theorem ExactViews.letter_recover (a : h.ExactViews s y K r) (u : 1 ≤ r) (i : Fin n) :
    K.BlackwellDominates ((h.letter i).observe s) := by
  have p : Injective (fun _ : Fin 1 => i) := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨G,b⟩ := a.recover p u
  refine ⟨⟨fun y => G (oneMap y)⟩,?_⟩
  ext x t
  rw [← at_one h s i p,← b,Channel.comp_apply,Channel.comp_apply,← oneMap.sum_comp]
  simp [oneMap]

theorem ExactViews.letter_law (a : h.ExactViews s y K r) (u : 1 ≤ r) (i : Fin n) :
    (h.letter i).observe (fun w => y w i) = K := by
  have p : Injective (fun _ : Fin 1 => i) := fun _ _ _ => Subsingleton.elim _ _
  ext x d
  have e := congrArg (fun A : Channel (Fin 1 → E) (Fin 1 → D) ℝ =>
    A (fun _ => x) (fun _ => d)) (a.law p u)
  rw [at_one h _ i p,Channel.power_apply,one_prod] at e
  refine Eq.trans ?_ e
  rw [observe_apply,observe_apply]
  congr 1
  apply mass_congr
  intro w
  simp [view,funext_iff]

theorem ExactViews.letter_forward (a : h.ExactViews s y K r) (u : 1 ≤ r) (i : Fin n) :
    ((h.letter i).observe s).BlackwellDominates K := by
  have := ν.nonempty.map y
  obtain ⟨g,e⟩ := (factorsThrough_iff y).mp a.read
  rw [← a.letter_law u i,e]
  exact ⟨_,(h.letter i).observe_map s (fun v => g v i)⟩

end Rati.Condensation.Law.Push
