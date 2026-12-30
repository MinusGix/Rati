/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingLabelTest
import Rati.Condensation.UniformImage

/-!
# Fitting error can be large even with zero archive overhead

Require the shared file to reproduce the state at the sampled
position. Storing the full word is optimal at every length.
The empirical price still has a square-root bias for the two
projections of every nonuniform product of two identical laws.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Fitting

variable {E X : Type} [Fintype E] [Nonempty E]

omit [Nonempty E] in
theorem state_given (μ : Law E) (y : E → X) :
    μ.given id y = μ.H id - μ.H y := by
  have k := (μ.given_zero_iff y id).mpr (fun _ _ e => congrArg y e)
  linarith only [k,μ.given_swap id y]

omit [Nonempty E] in
theorem state_charge (μ : Law E) (y : E → X) (i : E) :
    μ.charge id y i = log (μ.mass y (y i)) - log (μ.p i) := by
  have a : μ.mass (fun z => (id z,y z)) (id i,y i) = μ.mass id i := by
    exact mass_congr fun _ => ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e (congrArg y e)⟩
  rw [charge,a,μ.push_id]

variable [DecidableEq E]

omit [Nonempty E] in
theorem state_minimum (μ : Law E) (x : Bool → E → X) :
    minimumPrice μ x Channel.id 0 = μ.H id - min (μ.H (x false)) (μ.H (x true)) := by
  have a : ∃ i, FactorsThrough (x i) (id : E → E) := ⟨false,fun _ _ e => congrArg (x false) e⟩
  rw [Channel.id,label_minimum μ a,state_given,state_given]
  rcases le_total (μ.H (x false)) (μ.H (x true)) with h|h
  · rw [min_eq_left h,max_eq_left (sub_le_sub le_rfl h)]
  rw [min_eq_right h,max_eq_right (sub_le_sub le_rfl h)]

theorem state_gap_iff (μ : Law E) (x : Bool → E → X) :
    RootGap (designPrice x Channel.id 0) μ.p ↔
      μ.H (x false) = μ.H (x true) ∧
        ∃ z, μ.mass (x false) (x false z) ≠ μ.mass (x true) (x true z) := by
  have a : ∃ i, FactorsThrough (x i) (id : E → E) := ⟨false,fun _ _ e => congrArg (x false) e⟩
  rw [Channel.id,label_gap_iff μ a,state_given,state_given,sub_right_inj,Function.ne_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro z
  rw [state_charge,state_charge,ne_eq,sub_left_inj]
  exact not_congr ⟨log_injOn_pos (μ.mass_pos _ _) (μ.mass_pos _ _),congrArg log⟩

theorem iid_pair_gap_iff (μ : Law E) :
    RootGap (designPrice (pair E) Channel.id 0) (μ.prod μ).p ↔ ¬ μ.IsUniform := by
  have l : (μ.prod μ).H (pair E false) = μ.H id := (μ.prod_fst μ).H id
  have k : (μ.prod μ).H (pair E true) = μ.H id := (μ.prod_snd μ).H id
  rw [state_gap_iff,l,k,and_iff_right rfl]
  simp only [pair,μ.prod_fst μ _,μ.prod_snd μ _,Law.IsUniform,Prod.exists]
  push Not
  rfl

omit [Nonempty E] in
theorem state_archive (μ : Law E) (x : Bool → E → X) (n : ℕ) [NeZero n] :
    ((Channel.ofDet (id : Sample E n → Sample E n)).comp (experiment E n)).BlackwellDominates
      (experiment E n) ∧
    Decodes (words n x) (raw (words n x) id) ∧
    Protects ((μ.iid n).push_id.withIndex id) (Channel.id (Θ := E)) 0 ∧
    worst (μ.iid n) (words n x) (raw (words n x) id) = n * minimumPrice μ x Channel.id 0 := by
  refine ⟨?_,label_exact μ (s := id) (x := x) ⟨false,fun _ _ e => congrArg (x false) e⟩ n⟩
  change (Channel.id.comp _).BlackwellDominates _
  rw [Channel.id_comp]
  exact Channel.BlackwellDominates.refl _

end Rati.Condensation.TwoReader.Histogram
