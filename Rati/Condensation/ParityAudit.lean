/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAuditSharp
import Rati.Condensation.ParityTransferLimit
import Rati.Learning.SingleDecisionTest

/-!
# Two tasks are necessary and sufficient for an arbitrary record

The reference bit is neither perfect nor uninformative. Its class
is determined by two bounded decision values at the source prior.
The observation alphabet and encoding procedure are arbitrary.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

open DecisionTest Filter
open scoped Topology

variable (n : Noise) (i : Bool) {Y : Type} [Fintype Y] [Nonempty Y] (K : Channel State Y ℝ)

theorem accuracy : (bitChannel n).bayesValue (prior n) (predict i) = 1 - n.p :=
  (sub_eq_zero.mp (shortfall_bit n i)).symm

theorem pair : DecisionTest.Pair (bitChannel n) (prior n) (test n) (predict i)
    (scale n) ((1 - n.p) / 2) := by
  refine ⟨scale_pos n,div_pos (mass_pos n) two_pos,bounded n,predict_unit i,?_,?_⟩
  · intro D _ _ L
    rw [bit_value]
    exact power n L
  intro D _ _ L
  have l := transfer_linear n L i le_rfl
  rw [prediction_gap] at l
  linarith only [l]

theorem exact :
    (bitChannel n).decisions = K.decisions ↔
      K.bayesValue (prior n) (test n) ≤ 1 - 3 * n.p / 2 ∧
      1 - n.p ≤ K.bayesValue (prior n) (predict i) := by
  rw [(pair n i).exact,bit_value,accuracy,base]

theorem quantitative {x y : ℝ}
    (a : K.bayesValue (prior n) (test n) ≤ base n + x)
    (b : 1 - n.p - y ≤ K.bayesValue (prior n) (predict i)) :
    (bitChannel n).deficiency K ≤ scale n * x ∧
      K.deficiency (bitChannel n) ≤ (2 * y + (3 - n.p) * scale n * x) / (1 - n.p) := by
  rw [← bit_value] at a
  rw [← accuracy n i] at b
  obtain ⟨l,r⟩ := (pair n i).bound K (sub_le_iff_le_add'.mpr a) (sub_le_comm.mp b)
  refine ⟨l,?_⟩
  rw [le_div_iff₀ (mass_pos n)]
  rw [le_div_iff₀ (div_pos (mass_pos n) two_pos)] at r
  linarith only [r]

theorem limit {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (F : ∀ j, Channel State (I j) ℝ) :
    LimitExperiment F (bitChannel n) ↔
      Tendsto (fun j => (F j).bayesValue (prior n) (test n)) atTop (𝓝 (1 - 3 * n.p / 2)) ∧
      Tendsto (fun j => (F j).bayesValue (prior n) (predict i)) atTop (𝓝 (1 - n.p)) := by
  rw [(pair n i).limit,bit_value,accuracy,base]

theorem one_fails {A : Type} [Fintype A] [Nonempty A] (μ : ProbDist State ℝ)
    (v : State → A → ℝ) : ¬ Identifies (bitChannel n) μ v := by
  intro h
  rcases Identifies.endpoints h with ⟨G,g⟩ | ⟨G,g⟩
  · have z : bitChannel n (false,false) true = bitChannel n (true,true) true := by
      rw [← g]
      rfl
    simp [bit_true,announce] at z
    linarith only [z, (flip_mem ⟨n.pos, n.small⟩).2]
  have z : (G.comp (bitChannel n)) (false,true) (false,true) =
      (G.comp (bitChannel n)) (true,false) (false,true) := by
    simp [comp_apply,bit_true,bit_false,announce]
  rw [g] at z
  simp [Channel.id] at z

end Rati.Condensation.NoisyParity.Words.Public.Audit
