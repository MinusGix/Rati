/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RefinementGain
import Rati.Condensation.AgreementEntropy

/-!
# Predicting all other reports bounds the loss of total correlation
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {X Y : I → Type}
  (μ : Law E) {x : (i : I) → E → X i} {y : (i : I) → E → Y i}

/-- How much worse reader i predicts the entire collection of other
fine reports when given only its coarse report. -/
def localLoss (x : (i : I) → E → X i) (y : (i : I) → E → Y i) (i : I) :=
  μ.given (block y (Finset.univ.erase i)) (x i) -
    μ.given (block y (Finset.univ.erase i)) (y i)

variable (reads : ∀ i, Function.FactorsThrough (x i) (y i))
include reads

theorem localLoss_nonneg (i : I) : 0 ≤ μ.localLoss x y i :=
  sub_nonneg.mpr (μ.given_le _ (reads i))

private theorem loss_eq (i : I) :
    μ.localLoss x y i = μ.given (y i) (x i) -
      μ.given (y i) (fun w => (x i w,block y (Finset.univ.erase i) w)) := by
  let z := block y (Finset.univ.erase i)
  change μ.given z (x i) - μ.given z (y i) = _
  rw [μ.given_of_factor (reads i)]
  linarith only [μ.given_swap z (x i),μ.given_swap z (y i),
    μ.given_split_of_factor (reads i) z]

/-- Any one predictive loss is already paid by the total gain. -/
theorem localLoss_le (i : I) :
    μ.localLoss x y i ≤ μ.totalCorrelation y - μ.totalCorrelation x := by
  let A := Finset.univ.erase i
  have small : Function.FactorsThrough (block x A) (block y A) :=
    fun _ _ h => (block_eq _).mpr fun j hj => reads j ((block_eq _).mp h j hj)
  have zero := μ.gain_nonneg reads A
  have eq : insert i A = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  rw [← μ.gain_full reads,← eq]
  unfold correlationGain at zero ⊢
  rw [Finset.sum_insert (Finset.notMem_erase _ _),μ.joint_insert y,μ.joint_insert x,
    μ.loss_eq reads i]
  linarith only [zero,μ.given_le (x i) small,μ.given_split_of_factor (reads i) (block y A)]

omit reads [Fintype I] in
private theorem chain {Z : Type} (y : (i : I) → E → Y i) (z : E → Z)
    (i : I) (A : Finset I) :
    μ.given (block y (insert i A)) z =
    μ.given (y i) (fun w => (block y A w,z w)) + μ.given (block y A) z := by
  have eq : μ.H (fun w => (block y (insert i A) w,z w)) =
      μ.H (fun w => (y i w,block y A w,z w)) :=
    μ.H_congr (by simp [block_eq,and_assoc])
  rw [given,given,given,eq]
  ring

private theorem sum_remainders (A : Finset I) :
    ∑ i ∈ A, μ.given (y i) (fun w => (x i w,block y (Finset.univ.erase i) w)) ≤
      μ.given (block y A) (block x Finset.univ) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,given]
    exact sub_nonneg.mpr (μ.H_mono (fun _ _ h => congrArg Prod.snd h))
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,μ.chain]
    apply add_le_add _ ih
    apply μ.given_le
    intro w v h
    obtain ⟨l,r⟩ := Prod.mk.inj h
    have other : ∀ j, j ≠ i → y j w = y j v :=
      fun j ne => (block_eq _).mp r j (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    apply Prod.ext
    · exact (block_eq _).mpr fun j hj => other j (by rintro rfl; exact hi hj)
    apply (block_eq _).mpr
    intro j _
    rcases eq_or_ne j i with rfl|ne
    · exact l
    exact reads j (other j ne)

/-- Summing the local losses covers the entire change in total
correlation. This includes dependencies of order three or higher. -/
theorem gain_le_sum_localLoss :
    μ.totalCorrelation y - μ.totalCorrelation x ≤ ∑ i, μ.localLoss x y i := by
  have small : Function.FactorsThrough (block x Finset.univ) (block y Finset.univ) :=
    fun _ _ h => (block_eq _).mpr fun i hi => reads i ((block_eq _).mp h i hi)
  have a := μ.sum_remainders reads Finset.univ
  rw [μ.given_of_factor small] at a
  simp_rw [μ.loss_eq reads]
  rw [← μ.gain_full reads,correlationGain,Finset.sum_sub_distrib]
  exact sub_le_sub_left a _

end Rati.Condensation.Law
