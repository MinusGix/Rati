/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockLimit
import Rati.Condensation.TwoReaderRefinement

/-!
# The block limit survives refinements preserving mutual information
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E F D X Y Z S : Type} [Fintype E] [Fintype F] [Fintype D]
    (μ : Law E) (s : E → S)

theorem residual_eq (x : Bool → E → X) :
    residualInfo μ x s = μ.given (x false) s -
      μ.given (x false) (fun w => (x true w,s w)) := by
  have h : μ.H (fun w => (x false w,x true w,s w)) = μ.H (fun w => (reports x w,s w)) :=
    μ.H_congr (by simp [reports,and_assoc])
  simp only [residualInfo,given,h]
  ring

theorem residual_eq' (x : Bool → E → X) :
    residualInfo μ x s = μ.given (x true) s -
      μ.given (x true) (fun w => (x false w,s w)) := by
  have h : μ.H (fun w => (x true w,x false w,s w)) = μ.H (fun w => (reports x w,s w)) :=
    μ.H_congr (by simp [reports,and_assoc,and_left_comm])
  simp only [residualInfo,given,h]
  ring

variable {x : Bool → E → X} {y : Bool → E → Y}

/-- Conditional mutual information cannot increase when the two
readers independently forget part of their observations. -/
theorem residual_mono (refines : ∀ i, Function.FactorsThrough (x i) (y i)) :
    residualInfo μ x s ≤ residualInfo μ y s := by
  let z := fun (i : Bool) w => if i then Sum.inr (x i w) else Sum.inl (y i w)
  have step : residualInfo μ x s ≤ residualInfo μ z s := by
    rw [residual_eq',residual_eq']
    have a : μ.given (x true) s = μ.given (z true) s :=
      congrArg (· - _) (μ.H_congr (by simp [z]))
    have b : μ.given (z true) (fun w => (z false w,s w)) =
        μ.given (x true) (fun w => (z false w,s w)) :=
      congrArg (· - _) (μ.H_congr (by simp [z]))
    rw [b,← a]
    refine sub_le_sub le_rfl (μ.given_le _ ?_)
    intro u v e
    simp only [Prod.mk.injEq,z,Bool.false_eq_true,ite_false,Sum.inl.injEq] at e
    exact Prod.ext (refines _ e.1) e.2
  refine step.trans ?_
  rw [residual_eq,residual_eq]
  have a : μ.given (z false) s = μ.given (y false) s :=
    congrArg (· - _) (μ.H_congr (by simp [z]))
  have b : μ.given (z false) (fun w => (z true w,s w)) =
      μ.given (y false) (fun w => (z true w,s w)) :=
    congrArg (· - _) (μ.H_congr (by simp [z]))
  rw [b,a]
  refine sub_le_sub le_rfl (μ.given_le _ ?_)
  intro u v e
  have m := refines true (congrArg Prod.fst e)
  exact Prod.ext (by simp [z,m]) (congrArg (@Prod.snd Y S) e)

theorem help_refinement (refines : ∀ i, Function.FactorsThrough (x i) (y i))
    (same : info μ y ≤ info μ x) (i : Bool) : help μ x s i ≤ help μ y s i := by
  have r := residual_mono μ s refines
  have u := joint_gap μ x s
  have v := joint_gap μ y s
  have l (i) := μ.given_le s (refines i)
  unfold help
  cases i
  · linarith only [u,v,r,same,l true]
  linarith only [u,v,r,same,l false]

theorem meanHelp_refinement (refines : ∀ i, Function.FactorsThrough (x i) (y i))
    (same : info μ y ≤ info μ x) : meanHelp μ x s ≤ meanHelp μ y s :=
  div_le_div_of_nonneg_right (add_le_add (help_refinement μ s refines same false)
    (help_refinement μ s refines same true)) (by norm_num)

/-- Refining without adding mutual information preserves the lower
bound given by tension. -/
theorem tension_refinement (refines : ∀ i, Function.FactorsThrough (x i) (y i))
    (same : info μ y ≤ info μ x) : tension μ x s ≤ tension μ y s :=
  max_le_max (max_le_max (help_refinement μ s refines same false)
    (help_refinement μ s refines same true)) (residual_mono μ s refines)

variable {μ} {ν : Law F} {z : Bool → F → Z}

/-- New observations may depend on the block length. As long as
each still reveals its word and the two readers share no extra mutual
information, the same upper and lower bounds apply. -/
theorem refined_bounds {n : ℕ} {p : F → Fin n → E} (push : ν.Push (μ.iid n) p)
    (refines : ∀ i, Function.FactorsThrough (words n x i ∘ p) (z i))
    (same : info ν z ≤ info (μ.iid n) (words n x)) :
    n * singleRate μ x ≤ ν.bestExcess z ∧ ν.bestExcess z ≤ blockValue μ x n := by
  refine ⟨?_,best_of_refinement push refines same⟩
  rcases eq_or_ne n 0 with rfl|pos
  · simp only [Nat.cast_zero,zero_mul]
    exact ν.bestExcess_nonneg z
  have : NeZero n := ⟨pos⟩
  obtain ⟨G,inst,ρ,r,S,t,_,k,_,e⟩ := minimum ν z
  rw [raw_worst] at e
  have hr : ∀ i, Function.FactorsThrough (words n x i ∘ (p ∘ r)) (z i ∘ r) :=
    fun i _ _ he => refines i he
  refine (tensor_lower x (k.comp push) t).trans
    ((tension_refinement ρ t hr ?_).trans ((tension_le _ _ _).trans_eq e))
  rw [info_pull k,info_pull (k.comp push)]
  exact same

open Filter Topology

/-- The same limit holds for an arbitrary sequence of such refinements.
The masks and their alphabets may vary with n. -/
theorem refined_limit {W T : ℕ → Type} [∀ n, Fintype (W n)]
    (ρ : ∀ n, Law (W n)) (p : ∀ n, W n → Fin n → E)
    (v : ∀ n, Bool → W n → T n) (push : ∀ n, (ρ n).Push (μ.iid n) (p n))
    (refines : ∀ n i, Function.FactorsThrough (words n x i ∘ p n) (v n i))
    (same : ∀ n, info (ρ n) (v n) ≤ info (μ.iid n) (words n x)) :
    Tendsto (fun n : ℕ => (ρ n).bestExcess (v n) / n) atTop (𝓝 (singleRate μ x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (block_limit μ x) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),mul_comm]
    exact (refined_bounds (push n) (refines n) (same n)).1
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
    (refined_bounds (push n) (refines n) (same n)).2 (Nat.cast_nonneg _)

end Rati.Condensation.TwoReader
