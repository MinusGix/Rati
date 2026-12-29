/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryCapital
import RatiSLT.BinaryRatio
import RatiSLT.ProbePlan

/-! # Products of predictable bets

A payoff schedule may use all the past observations. Normalizing
each payoff by its conditional expectation gives a nonnegative
martingale. This bounds the entire sequence of realized products by
a finite random multiple of the products of their conditional means.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Set Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {D : (n : ℕ) → ProbDist (Row n) ℝ} {n : ℕ}

abbrev Payoff := (n : ℕ) → Row n → Bool → ℝ

def nodeProduct (F : Payoff) : Weight
  | 0, _ => 1
  | n + 1, a => nodeProduct F n (Fin.init a) * F n (Fin.init a) (a (Fin.last n))

theorem nodeProduct_follow (F : Payoff) (a : Row n) (b : Bool) :
    nodeProduct F (n + 1) (follow a b) = nodeProduct F n a * F n a b := by
  simp only [nodeProduct, follow, Fin.init_snoc, Fin.snoc_last]

omit [MeasurableSpace Ω] in
theorem nodeProduct_history (F : Payoff) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    nodeProduct F n (history X n ω) =
      ∏ i ∈ Finset.range n, F i (history X i ω) (X i ω) := by
  induction n with
  | zero => simp [nodeProduct]
  | succ n ih => rw [history_succ, nodeProduct_follow, ih, Finset.prod_range_succ]

theorem Capital.ae_bound {f : Weight}
    (hf : Capital (fun n a => D n a) f) (hd : Coherent (fun n a => D n a))
    (hp : ∀ n a, 0 < D n a)
    (hX : ∀ n, MeasurePreserving (history X n) P (D n).toPMF.toMeasure) :
    ∀ᵐ ω ∂P, ∃ C > (0 : ℝ), ∀ n, f n (history X n ω) ≤ C := by
  filter_upwards [(hf.weight hd).ae_ratio_limit hX hp] with ω h
  obtain ⟨_, _, ht⟩ := h
  obtain ⟨C, hc⟩ := ht.bddAbove_range
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun n => ?_⟩
  have hm := hc (mem_range_self n)
  simp only [ratioProcess, mul_div_cancel_left₀ _ (hp _ _).ne'] at hm
  exact hm.trans (le_max_right _ _)

end Rati.SLT.BinaryEvidence

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

def prediction (H : ProbePlan) (u : ℝ) (n : ℕ) (a : Row n) := choice (H.pick n a * u)

theorem capital_product {F : Payoff} (hf : ∀ n a b, 0 ≤ F n a b)
    (he : ∀ n a, (H.prediction u n a).expect (F n a) = 1) :
    Capital (fun n a => H.law u n a) (nodeProduct F) := by
  constructor
  · intro m a
    induction m with
    | zero => exact zero_le_one
    | succ n ih => exact mul_nonneg (ih _) (hf _ _ _)
  intro n a
  have hs := he n a
  simp only [prediction, ProbDist.expect, Fintype.sum_bool] at hs
  rw [law_follow, law_follow, nodeProduct_follow, nodeProduct_follow]
  linear_combination H.law u n a * nodeProduct F n a * hs

variable [IsProbabilityMeasure P]

theorem Follows.ae_product_bound (hx : Follows P H u X) {F : Payoff} {M : Weight}
    (hf : ∀ n a b, 0 ≤ F n a b) (hm : ∀ n a, 0 < M n a)
    (he : ∀ n a, (H.prediction u n a).expect (F n a) = M n a) :
    ∀ᵐ ω ∂P, ∃ C > (0 : ℝ), ∀ n,
      (∏ i ∈ Finset.range n, F i (history X i ω) (X i ω)) ≤
        C * ∏ i ∈ Finset.range n, M i (history X i ω) := by
  let G : Payoff := fun i a b => F i a b / M i a
  have hg : Capital (fun n a => H.law u n a) (nodeProduct G) := by
    refine capital_product (fun i a b => div_nonneg (hf i a b) (hm i a).le) ?_
    intro i a
    simp only [ProbDist.expect, G, ← mul_div_assoc, ← Finset.sum_div]
    exact (congrArg (· / M i a) (he i a)).trans (div_self (hm i a).ne')
  filter_upwards [hg.ae_bound (H.coherent u) (fun _ => H.law_pos u) hx] with ω h
  obtain ⟨C, hc, hb⟩ := h
  refine ⟨C, hc, fun n => ?_⟩
  have ht := hb n
  simp only [nodeProduct_history, G, Finset.prod_div_distrib] at ht
  exact (div_le_iff₀ (Finset.prod_pos fun i _ => hm i _)).mp ht

end Rati.SLT.DiscountProbe.ProbePlan
