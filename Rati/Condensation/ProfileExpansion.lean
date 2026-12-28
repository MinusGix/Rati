/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EmbeddingWeights

/-!
# Pulling back and expanding arbitrary profile tests

Two applications of the same tensor identity. Grouping embeddings
is exact. Conversely, an indicator test for each profile expands
any table into pure products with one fixed factor per slot.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {V I K D Y : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    [Fintype D] {κ : Law D}

theorem response_hit (x : V → K) (F : (V → K) → ℂ) : response (hit ∘ x) F = F x := by
  rw [response,sum_eq_single x]
  · simp [Consensus.tensor,hit]
  · intro y _ h
    obtain ⟨j,e⟩ := not_forall.mp (mt funext h)
    rw [Consensus.tensor,prod_eq_zero (mem_univ j) (by
      rw [comp_apply,hit,ite_eq_right (Ne.symm e)]),zero_mul]
  simp

theorem response_group [Fintype I] (P : Spectrum κ K) (i : I → Aut) (u : V → I → ℂ)
    (F : (V → K) → ℂ) :
    response u (fun x => F (P.node ∘ i ∘ x)) =
      response (fun v => grouped P i (u v)) F := by
  unfold grouped
  rw [← transfer]
  exact congrArg (response u) (funext fun x => (response_hit _ F).symm)

omit [Fintype K] in
theorem expand_table [Finite K] [Fintype Y] {p : Y → ℝ} {π : I → K} {i : I → Aut} {v : Y → K → ℂ}
    (h : ∀ z k, ∑ y, act (i z) (p y) * v y k = hit (π z) k) (F : (V → K) → ℂ) :
    ∃ c : (V → Y) → ℂ, ∀ x : V → I,
      F (π ∘ x) = ∑ a, c a * (∏ j, act (i (x j)) (p (a j))) := by
  let _ := Fintype.ofFinite K
  refine ⟨fun a => response (v ∘ a) F,fun x => ?_⟩
  let u (j : V) (y : Y) := act (i (x j)) (p y)
  have e : (fun j => push (u j) v) = hit ∘ π ∘ x := funext fun j => funext fun k => h _ k
  have g := transfer u v F
  rw [e,response_hit] at g
  rw [← g,response]
  exact sum_congr rfl fun a _ => mul_comm ..

end Rati.Condensation.Law.Marginal.Arithmetic
