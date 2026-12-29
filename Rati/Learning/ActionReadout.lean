/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ActionSeparation

/-!
# Estimation by simulated decisions on a single observation

One decoder turns arbitrary pointwise guarantees into a pointwise
estimate. The same decoder also preserves uniform guarantees. No
sample splitting or independence between different tasks is needed.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B J D : Type*} [Fintype B] [MetricSpace D]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}
    {F : Θ → D} {L : J → Θ → B → ℝ}

variable {d : J → ∀ i, A i → ProbDist B ℝ}
    [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]

def taskLoss (P : Sequence Θ A) (L : J → Θ → B → ℝ)
    (d : J → ∀ i, A i → ProbDist B ℝ) (j : J) (i : ℕ) (x : Θ) :=
  (P i x).expect fun w => (d j i w).expect (L j x)

/-- At each precision the error probability is bounded by a finite
weighted sum of expected losses, with weights independent of time. -/
theorem ActionSeparates.error_bound (h : ActionSeparates L F)
    (hl : ∀ j a, Continuous (fun x => L j x a)) (hn : ∀ j x a, 0 ≤ L j x a)
    (hf : Continuous F) (P : Sequence Θ A) (d : J → ∀ i, A i → ProbDist B ℝ) :
    ∃ R, ∀ ε > 0, ∃ s : Finset J, ∃ r > 0, ∀ᶠ i in atTop, ∀ x,
      error P F R i x ε ≤ (∑ j ∈ s, taskLoss P L d j i x) / r := by
  classical
  let v (j : J) (x : Θ) (i : ℕ) (w : A i) := (d j i w).expect (L j x)
  have hv (j x y i w r) (he : ∀ a, 2 * r ≤ L j x a + L j y a) :
      2 * r ≤ v j x i w + v j y i w := by
    unfold v
    rw [← ProbDist.expect_add]
    exact ((d j i w).expect_const _).symm.trans_le ((d j i w).expect_mono he)
  obtain ⟨R, hr⟩ := h.decoder hl hf v hv
  refine ⟨R, fun ε he => ?_⟩
  obtain ⟨s, r, hpos, hd⟩ := hr ε he
  refine ⟨s, r, hpos, ?_⟩
  filter_upwards [hd] with i hi
  intro x
  rw [le_div_iff₀ hpos, error, ProbDist.chance, ← ProbDist.expect_mul_const]
  have hsum : (∑ j ∈ s, taskLoss P L d j i x) =
      (P i x).expect (fun w => ∑ j ∈ s, v j x i w) := by
    unfold taskLoss v
    simp only [ProbDist.expect, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum]
  refine (P i x).expect_mono fun w => ?_
  have hp (j : J) (_ : j ∈ s) : 0 ≤ v j x i w :=
    Finset.sum_nonneg fun a _ => mul_nonneg ((d j i w).nonneg a) (hn j x a)
  split
  · rename_i ha
    obtain ⟨j, hj, hu⟩ := hi w x ha
    rw [one_mul]
    exact hu.trans (Finset.single_le_sum hp hj)
  rw [zero_mul]
  exact Finset.sum_nonneg hp

theorem ActionSeparates.consistent (h : ActionSeparates L F)
    (hl : ∀ j a, Continuous (fun x => L j x a)) (hn : ∀ j x a, 0 ≤ L j x a)
    (hf : Continuous F)
    (ht : ∀ j x, Tendsto (fun i => taskLoss P L d j i x) atTop (𝓝 0)) :
    ∃ R, Consistent P F R := by
  obtain ⟨R, hr⟩ := h.error_bound hl hn hf P d
  refine ⟨R, fun x ε hε => ?_⟩
  obtain ⟨s, r, _, hd⟩ := hr ε hε
  have he := (tendsto_finsetSum s (fun j _ => ht j x)).div_const r
  rw [Finset.sum_const_zero, zero_div] at he
  exact squeeze_zero' (.of_forall fun _ => ProbDist.chance_nonneg _ _)
    (hd.mono fun _ hi => hi x) he

theorem ActionSeparates.estimable (h : ActionSeparates L F)
    (hl : ∀ j a, Continuous (fun x => L j x a)) (hn : ∀ j x a, 0 ≤ L j x a)
    (hf : Continuous F)
    (ht : ∀ j ε, 0 < ε → ∀ᶠ i in atTop, ∀ x, taskLoss P L d j i x ≤ ε) :
    Estimable P F := by
  obtain ⟨R, hr⟩ := h.error_bound hl hn hf P d
  refine ⟨R, fun ε hε δ hδ => ?_⟩
  obtain ⟨s, r, hp, hd⟩ := hr ε hε
  let q := δ * r / (s.card + 1 : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hs : ∀ᶠ i in atTop, ∀ j ∈ s, ∀ x, taskLoss P L d j i x ≤ q :=
    (eventually_all_finset s).mpr fun j _ => ht j q hq
  filter_upwards [hd, hs] with i hi hi'
  intro x
  refine (hi x).trans ((div_le_iff₀ hp).mpr ?_)
  apply le_trans (Finset.sum_le_sum fun j hj => hi' j hj x)
  rw [Finset.sum_const, nsmul_eq_mul]
  have he : (s.card + 1 : ℝ) * q = δ * r := mul_div_cancel₀ _ (by positivity)
  linarith

end Rati.Learning.Experiments
