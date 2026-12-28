/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProfileEdges
import Rati.Condensation.GiantComponent
import Rati.Condensation.PatternBounds

/-!
# One fallback table suffices

A reliable pattern reads the desired product from distinct slots.
Every other pattern vanishes on all assignments with at most r
exceptions. The sum of their weights multiplies the entire fallback
table, so its entries can subsequently be rounded together.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {I D K : Type} [Fintype D] {κ : Law D} {A : Set ℝ} {i : I → Aut}
    {W : I → I → ℂ} {P : Spectrum κ K} {t r m : ℕ} {e s : Edges t} {C : ℝ}

def Spectrum.payoff (P : Spectrum κ K) (d : Fin m → D) (k : K) := ∏ j, P.q k (d j)

private theorem positions (K : Type) (s : Edges t) :
    ∃ j : Fin t ↪ Slot t, Reliable K s → ∀ y : Slot t → K, (∀ u ∈ s, y u.1 = y u.2) →
      ∃ k, Tolerates (3 * t) y k ∧ ∀ m, y (j m) = k := by
  by_cases a : Reliable K s
  · exact ⟨a.choose,fun _ => a.choose_spec⟩
  exact ⟨Fin.castLEEmb (show t ≤ 8 * t by omega),fun b => (a b).elim⟩

theorem Gate.reliable (a : Gate A i (P.node ∘ i) W) (p : 0 < t) (z : 2 * r ≤ t)
    (d : Hits e (2 * t)) {x : Slot t → I} {j : I} (w : Tolerates r x j)
    (l : pattern W e s x ≠ 0) : Reliable K s := by
  obtain ⟨S,c,u⟩ := w
  apply Arithmetic.reliable p z d c
  intro v h f g
  by_contra k
  apply prod_ne_zero_iff.mp (right_ne_zero_of_mul l) v (mem_sdiff.mpr ⟨h,k⟩)
  rw [edge,u _ f,u _ g,a.diag,sub_self]

structure Split (A : Set ℝ) (i : I → Aut) (P : Spectrum κ K)
    (r : ℕ) (C : ℝ) (F : (Slot t → K) → ℂ) (G B : (Slot t → I) → ℂ) : Prop where
  main : G ∈ forms A i (fun _ => 2048 + 1)
  fall : B ∈ forms A i (fun _ => 2048)
  bound : ∀ x, ‖B x‖ ≤ C ^ t
  zero : ∀ x j, Tolerates r x j → B x = 0
  identity : ∀ x, G x + B x * F (P.node ∘ i ∘ x) = F (P.node ∘ i ∘ x)

theorem Gate.split (a : Gate A i (P.node ∘ i) W) (h : ∀ j k, ‖W j k‖ + ‖1 - W j k‖ ≤ C)
    (l : 1 ≤ C) (u : ∀ d, κ.p d ∈ A) (p : 0 < t) (z : 2 * r ≤ t) (g : m ≤ t)
    (d : Fin m → D) {F : (Slot t → K) → ℂ}
    (w : ∀ y k, Tolerates (3 * t) y k → F y = P.payoff d k) :
    ∃ G B, Split A i P r (C ^ 8192) F G B := by
  classical
  obtain ⟨e,b,y⟩ := bounded_edges p
  choose j q using positions (t := t) K
  let c (s : Edges t) := (Fin.castLEEmb g).trans (j s)
  let Z (s : Edges t) (x : Slot t → I) := ∏ l, act (i (x (c s l))) (κ.p (d l))
  let good := e.powerset.filter (Reliable K)
  let bad := e.powerset.filter fun s => ¬Reliable K s
  have k (s) (r : s ∈ e.powerset) : pattern W e s ∈ forms A i (fun _ => 2048) :=
    forms.mono y (a.pattern_form r)
  refine ⟨fun x => ∑ s ∈ good, pattern W e s x * Z s x,
    fun x => ∑ s ∈ bad, pattern W e s x,?_,?_,pattern_subset (filter_subset ..) h y l,?_,?_⟩
  · exact forms.sum (F := fun s x => pattern W e s x * Z s x)
      fun s f => forms.mul (k _ (mem_filter.mp f).1) (word_form (c s) (fun l => u (d l)))
  · exact forms.sum (F := pattern W e) fun s f => k _ (mem_filter.mp f).1
  · intro x j v
    exact sum_eq_zero fun s m => Classical.byContradiction fun f =>
       (mem_filter.mp m).2 (a.reliable p z b v f)
  intro x
  let Y := P.node ∘ i ∘ x
  have v (s) (m : s ∈ good) : pattern W e s x * Z s x = pattern W e s x * F Y := by
    by_cases r : pattern W e s x = 0
    · rw [r,zero_mul,zero_mul]
    obtain ⟨k,n,o⟩ := q s (mem_filter.mp m).2 Y fun e f =>
      a.agree _ _ (prod_ne_zero_iff.mp (left_ne_zero_of_mul r) e f)
    rw [w _ _ n]
    refine congrArg (pattern W e s x * ·) ?_
    unfold Z Spectrum.payoff
    refine prod_congr rfl fun l _ => ?_
    rw [← P.value,← show Y (c s l) = k from o _]
    rfl
  rw [sum_congr rfl v,← sum_mul,← add_mul]
  have t' : ∑ s ∈ good, pattern W e s x + ∑ s ∈ bad, pattern W e s x = 1 :=
    (sum_filter_add_sum_filter_not _ _ _).trans (Consensus.total W e x)
  rw [t',one_mul]

end Rati.Condensation.Law.Marginal.Arithmetic
