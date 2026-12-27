/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HistoryPrice

/-!
# The cost of an extra common record

A record that either reader can reconstruct from the public
message and their own reports can have only a small entropy
given the message. The estimate charges both reconstruction
uncertainties and the slack in the original price.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function
variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {n : ℕ} {z : F → Fin n → E} (x : Bool → E → X)
    (h : ν.Push (μ.iid n) z) (s : F → S)

variable {T : Type} (t : F → T)

def sideCost (ν : Law F) (x : Bool → F → X) (s : F → S) (t : F → T) (i : Bool) :=
  ν.given t (fun w => (x i w,s w))

omit [Fintype E] in
theorem given_extra (f : F → X) :
    ν.given (fun w => (t w,s w)) f =
      ν.given s f + ν.given t (fun w => (f w,s w)) := by
  have e : ν.H (fun w => ((t w,s w),f w)) = ν.H (fun w => (t w,f w,s w)) :=
    ν.H_congr (by simp [and_assoc,and_comm])
  have g : ν.H (fun w => (f w,s w)) = ν.H (fun w => (s w,f w)) :=
    ν.H_congr (by simp [and_comm])
  rw [given,given,given,e,g]
  ring

theorem supplement_one {p : F → E} (a : ν.Push μ p) :
    let y := fun i => x i ∘ p
    let q := fun w => (t w,s w)
    let v := price x a s + sideCost ν y s t false + sideCost ν y s t true
    tension ν y q ≤ v ∧ ν.given t s + residualInfo ν y q ≤ v := by
  intro y q v
  have j : ν.given s p ≤ ν.given q p := by
    unfold q
    rw [given_extra]
    exact le_add_of_nonneg_right (ν.given_nonneg _ _)
  have g : ν.given q p ≤ hiddenEntropy ν y q :=
    ν.given_le _ fun _ _ e => congrArg (reports x) e
  have e : ν.H q = ν.given t s + ν.H s := (sub_add_cancel _ _).symm
  have k (i : Bool) : ν.given q (y i) = ν.given s (y i) + sideCost ν y s t i :=
    given_extra s t _
  have b (i : Bool) : 0 ≤ sideCost ν y s t i := ν.given_nonneg _ _
  have d : objective ν y s = price x a s + ν.given s p := (sub_add_cancel _ _).symm
  rw [objective] at d
  have l := (le_max_left _ _).trans ((le_max_left _ _).trans_eq d)
  have r := (le_max_right _ _).trans ((le_max_left _ _).trans_eq d)
  have u := (le_max_right _ _).trans_eq d
  have m : ν.given t s + residualInfo ν y q ≤ v := by
    unfold v
    linarith only [joint_gap ν y q,g,j,k false,k true,u,e]
  refine ⟨?_,m⟩
  rw [tension,max_le_iff,max_le_iff]
  unfold help v
  exact ⟨⟨by linarith only [k false,b true,g,j,l],by linarith only [k true,b false,g,j,r]⟩,
    (le_add_of_nonneg_left (ν.given_nonneg _ _)).trans m⟩

theorem supplement_price (hn : 0 < n) :
    let f := fun i => words n x i ∘ z
    singleRate μ x * ν.given t s ≤
      (price (words n x) h s - n * singleRate μ x +
        sideCost ν f s t false + sideCost ν f s t true) * info μ x := by
  intro f
  obtain ⟨l,j⟩ := supplement_one (words n x) s t h
  have a := (tension_slack (words n x) h l).2
  rw [singleRate_words,info_pull h,info_words] at a
  have b := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr j)
    (mul_nonneg (Nat.cast_nonneg n) (singleRate_nonneg μ x))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)
  linarith only [a,b]

end Rati.Condensation.TwoReader.Experiment
