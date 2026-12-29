/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryImplementation
import Rati.Learning.PrefixComparison

/-!
# Rare events under arbitrary local feedback

If the weighted information series is finite, the probability of
any rare event in the received transcript tends to zero at both
truths. Each test can use a different policy and horizon. The
received laws may have zeros, even for a noiseless channel.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Real Experiments Panel.RandomReport

variable {Θ : Type*} {U Y : ℕ → Type*} [∀ i, Fintype (U i)] [∀ i, Fintype (Y i)]
    {N : ℕ → ℕ} {p : Sequence Θ U} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {x y : Θ} {n : ℕ}

private theorem bind_domination {A B : Type*} [Fintype A] [Fintype B]
    {P Q : ProbDist A ℝ} {C : ℝ} (h : ∀ a, P a ≤ C * Q a)
    (I : A → ProbDist B ℝ) (z : B) : P.bind I z ≤ C * Q.bind I z := by
  rw [bind_apply, bind_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h a) ((I a).nonneg z)

theorem Causal.uniformAC {u : ℕ → ℕ}
    {P : ∀ i, Θ → ProbDist (History (Outputs N Y) (u i)) ℝ}
    (h : ∀ i, Causal K p (u i) (P i))
    (hp : ∀ i a, 0 < p i x a) (hq : ∀ i a, 0 < p i y a)
    (hr : ∀ i, 0 < bhattacharyya (p i x) (p i y))
    (hs : Summable (fun i => total (K i) * (1 - bhattacharyya (p i x) (p i y)))) :
    UniformAC (fun i => P i x) (fun i => P i y) := by
  apply UniformAC.of_summable u (summable_logBound hs)
    (fun i => div_nonneg (information_nonneg _ _ _) (le_max_of_le_right (hr i).le))
  intro m
  let a (t : Θ) i := (p i t).iid (N i)
  obtain ⟨C, hc, hd⟩ := prefixSplice_dominated (p := a x) (q := a y)
    (fun i w => by
      rw [show a y i = (p i y).iid (N i) from rfl, iid_apply]
      exact Finset.prod_pos fun j _ => hq i (w j)) m
  let q : Sequence Bool U := fun i b =>
    if b then p i x else prefixSplice (fun i => p i x) (fun i => p i y) m i
  have he (i) : (q i false).iid (N i) = prefixSplice (a x) (a y) m i := by
    simp only [q, prefixSplice, Bool.false_eq_true, ↓reduceIte, a]
    split <;> rfl
  have hl (i) : logBound (K i) (q i true) (q i false) =
      if m ≤ i then logBound (K i) (p i x) (p i y) else 0 := by
    simp only [q, prefixSplice, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    simp [logBound, information, Coding.affinity_self]
  refine ⟨C, hc, fun i => ?_⟩
  obtain ⟨I, hi, hI⟩ := (h i).implementation Bool
  refine ⟨(original N q (u i) false).bind I, ?_, ?_⟩
  · rw [hi]
    apply bind_domination
    simp only [original, accumulated, he]
    exact hd (u i)
  have hr' (i) : 0 < bhattacharyya (q i true) (q i false) := by
    simp only [q, prefixSplice, Bool.false_eq_true, ↓reduceIte]
    split
    · exact hr _
    rw [Coding.affinity_self]
    exact zero_lt_one
  have hb := (hI q).bound (x := true) (y := false) hp hr'
  simp_rw [hl] at hb
  rw [hi]
  exact hb

end Rati.Learning.BinaryLink
