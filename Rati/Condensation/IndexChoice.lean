/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GatedIndex

/-!
# Buying one of two indices from a word of mixed letters

Use the first alphabet whenever it has enough positions. The
complement then always has enough positions for the second.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

variable {E U V X Y : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    {μ : Law E} {ν : Law U} {κ : Law V} {α : Law X} {β : Law Y} {n m k r : ℕ}

def activeSet (p : Fin n → Bool) := univ.filter fun i => p i = true

theorem enough_of_card {p : Fin n → Bool} (a : m ≤ (activeSet p).card) : Enough m p := by
  have e : Fintype.card (Fin m) ≤ Fintype.card (activeSet p) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact a
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  exact ⟨f.trans (Function.Embedding.subtype _),fun i => (mem_filter.mp (f i).property).2⟩

theorem active_flip (p : Fin n → Bool) :
    activeSet (fun i => !p i) = (activeSet p)ᶜ := by
  ext i
  cases a : p i <;> simp [activeSet,a]

def useFirst (m : ℕ) (p : Fin n → Bool) := decide (m ≤ (activeSet p).card)

theorem use_other (p : Fin (m + k) → Bool) (l : (!useFirst m (fun i => !p i)) = true) :
    Enough k p := by
  have a : ¬m ≤ (activeSet (fun i => !p i)).card := fun u => by
    simp [useFirst,u] at l
  rw [active_flip,card_compl,Fintype.card_fin] at a
  exact enough_of_card (by omega)

theorem choose_index (R : Refresh μ ν) (S : Refresh μ κ)
    (h : ∀ x, S.active x = !R.active x)
    {f : (Fin m → U) → X} {g : (Fin k → V) → Y}
    (a : IsolatedDraw ν α r f) (b : IsolatedDraw κ β r g) :
    ∃ p : (Fin (m + k) → E) → Bool, ∃ z v, Gated μ α r p z ∧ Gated μ β r (fun x => !p x) v := by
  obtain ⟨z,u⟩ := R.gated (n := m+k) a (useFirst m)
    (fun _ c => enough_of_card (of_decide_eq_true c))
  obtain ⟨v,c⟩ := S.gated b (fun p => !useFirst m (fun i => !p i)) use_other
  refine ⟨_,z,v,u,?_⟩
  simpa only [comp_def,h,Bool.not_not] using c

end Rati.Condensation.Law.Marginal.Table
