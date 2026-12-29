/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramSupport

/-!
# A single shared table for the two visible words

The set of possible pairs may shrink, and either report may hide
arbitrarily many states. Compare to every fixed block length first.
Then take the block limit on the actual source.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist
open Filter Topology

variable {E F X : Type} [Fintype E] [Fintype F] [Finite X] {n : ℕ} {a : ℝ}
    {x : Bool → E → X} {s : Sample E n → Label E n}

/-- The same bound holds for an arbitrary law on a subset, and
after splitting a letter into any number of hidden states. -/
theorem Keeps.image (h : Keeps x s a) (μ : Law F) (p : F → E) :
    let y := fun i => x i ∘ p
    let z := s ∘ word n p
    worst (μ.iid n) (words n y) (raw (words n y) z) ∈
      Icc (n * singleRate μ y) (n * singleRate μ y + a) := by
  intro y z
  refine ⟨(block_lower μ y n).trans
    (best_le (x := words n y) (μ.iid n).push_id (raw_decodes _ z)),?_⟩
  rw [raw_worst]
  obtain ⟨ν,t⟩ := approximate μ p
  apply ge_of_tendsto (((block_limit μ y).const_mul (n:ℝ)).add_const a)
  filter_upwards [eventually_gt_atTop 0] with k hk
  apply le_of_tendsto_of_tendsto (objective_limit t n x s)
    ((((block_value_limit t x k).div_const (k:ℝ)).const_mul (n:ℝ)).add_const a)
  refine Eventually.of_forall fun j => ?_
  have b := (h.2.2 (ν j)).2
  rw [raw_worst] at b
  exact b.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (per_pair_lower (ν j) x hk) (by positivity)) _)

def pair (X : Type) : Bool → X × X → X
  | false => Prod.fst
  | true => Prod.snd

/-- Choose the encoder even before the observation maps are known.
It sees exactly the pair of report words. No assumptions on their
joint support, the underlying state space or its probabilities. -/
theorem reports_only (X : Type) [Fintype X] (n : ℕ) :
    ∃ s : Sample (X × X) n → Label (X × X) n,
      (∀ w, (s w).2 = counts n w) ∧
      ∀ {F : Type} [Fintype F] (μ : Law F) (x : Bool → F → X),
        let y := words n x
        let z := s ∘ word n (reports x)
        Decodes y (raw y z) ∧ worst (μ.iid n) y (raw y z) ∈
          Icc (n * singleRate μ x)
            (n * singleRate μ x + allowance (Fintype.card (X × X)) n) := by
  obtain ⟨s,h⟩ := universal (pair X) n
  refine ⟨s,h.1,fun μ x => ⟨raw_decodes _ _,?_⟩⟩
  have k := h.image μ (reports x)
  have e : (fun i => pair X i ∘ reports x) = x := funext fun i => by cases i <;> rfl
  simpa only [e] using k

end Rati.Condensation.TwoReader.Histogram
