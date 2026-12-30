/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DisclosureDirect
import Rati.Condensation.ExactFull

/-!
# Deterministic labels that attain the price at every length

If the label reveals one report, the fixed word of labels
is optimal for every law. In general this requires just the
direct-price test at the particular law under consideration.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E X D : Type} [Fintype E] [Fintype D] [DecidableEq D]
    {μ : Law E} {x : Bool → E → X} {s : E → D} {n : ℕ} [NeZero n]

theorem observe_label {F : Type} [Fintype F] {ν : Law F} {p : F → E}
    (h : ν.Push μ p) (s : E → D) :
    h.observe (s ∘ p) = Channel.ofDet s := by
  classical
  rw [← h.observe_map,observe_state,Channel.comp_id]
  congr
  exact Subsingleton.elim _ _

theorem read_label (μ : Law E) (s : E → D) (n : ℕ) [NeZero n] :
    (Channel.ofDet (uncurry (id : (Fin n → D) → Fin n → D))).comp
      ((μ.iid n).push_id.withIndex (word n s)) = Channel.ofDet s := by
  classical
  let l := uncurry (id : (Fin n → D) → Fin n → D)
  let u := fun w : (Fin n → E) × Fin n => (word n s w.1,w.2)
  have h := (μ.iid n).push_id.atPosition.observe_map u l
  rw [Subsingleton.elim (fun a b : D => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq D)] at h
  exact h.trans (observe_label (μ.iid n).push_id.atPosition s)

theorem label_price (μ : Law E) (x : Bool → E → X) (s : E → D) :
    directPrice μ x (Channel.ofDet s) = objective μ x s := by
  have o : μ.push_id.observe s = Channel.ofDet s := observe_label μ.push_id s
  rw [← o,direct_observe,price,(μ.given_zero_iff s id).mpr (fun _ _ e => congrArg s e),sub_zero]
  rfl

theorem label_file (μ : Law E) (x : Bool → E → X) (s : E → D) (n : ℕ) :
    worst (μ.iid n) (words n x) (raw (words n x) (word n s)) =
      n * directPrice μ x (Channel.ofDet s) := by
  rw [raw_worst,objective_product,label_price]

omit [Fintype D] [DecidableEq D] in
theorem residual_of_read (μ : Law E) (a : ∃ i, FactorsThrough (x i) s) :
    residualInfo μ x s = 0 := by
  obtain ⟨_|_,f⟩ := a
  · rw [residual_eq,(μ.given_zero_iff _ _).mpr f,
      (μ.given_zero_iff _ _).mpr (fun _ _ e => f (congrArg Prod.snd e)),sub_zero]
  rw [residual_eq',(μ.given_zero_iff _ _).mpr f,
    (μ.given_zero_iff _ _).mpr (fun _ _ e => f (congrArg Prod.snd e)),sub_zero]

theorem label_optimal (μ : Law E) (a : ∃ i, FactorsThrough (x i) s) :
    minimumPrice μ x (Channel.ofDet s) 0 = directPrice μ x (Channel.ofDet s) := by
  have o : μ.push_id.observe s = Channel.ofDet s := observe_label μ.push_id s
  rw [← o,direct_optimal_iff]
  have z : residualInfo μ (fun i => x i ∘ id) s = 0 := residual_of_read μ a
  rw [z,add_zero]
  exact (disclosure_order x μ.push_id s false).trans (le_max_left _ _)

theorem label_minimum (μ : Law E) (a : ∃ i, FactorsThrough (x i) s) :
    minimumPrice μ x (Channel.ofDet s) 0 = max (μ.given s (x false)) (μ.given s (x true)) := by
  rw [label_optimal μ a,label_price,objective,joint_gap,residual_of_read μ a,zero_add]
  exact max_eq_left ((show hiddenEntropy μ x s ≤ μ.given s (x false) from
    sub_nonneg.mp (help_nonneg μ x s false)).trans (le_max_left _ _))

theorem label_exact (μ : Law E) (a : ∃ i, FactorsThrough (x i) s) (n : ℕ) [NeZero n] :
    Decodes (words n x) (raw (words n x) (word n s)) ∧
    Protects ((μ.iid n).push_id.withIndex (word n s)) (Channel.ofDet s) 0 ∧
    worst (μ.iid n) (words n x) (raw (words n x) (word n s)) =
      n * minimumPrice μ x (Channel.ofDet s) 0 := by
  have : Nonempty D := μ.nonempty.map s
  refine ⟨raw_decodes _ _,protects_of_simulates le_rfl
    (Channel.simulates_zero.mpr ⟨_,read_label μ s n⟩),?_⟩
  rw [label_file,label_optimal μ a]

end Rati.Condensation.TwoReader.Experiment
