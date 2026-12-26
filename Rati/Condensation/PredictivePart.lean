/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PredictiveReports

/-!
# Common information survives prediction of the other readers
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {X Y : I → Type}
  (μ : Law E) {x : (i : I) → E → X i} {y : (i : I) → E → Y i}

variable (reads : ∀ i, Function.FactorsThrough (x i) (y i))
include reads

/-- Any forecast about the other readers loses at most the loss on
their joint report. -/
theorem given_loss {S : Type} {s : E → S} (i : I)
    (other : Function.FactorsThrough s (block y (Finset.univ.erase i))) :
    μ.given s (x i) - μ.given s (y i) ≤ μ.localLoss x y i := by
  have r : Function.FactorsThrough (fun w => (s w,x i w)) (fun w => (s w,y i w)) :=
    fun _ _ h => Prod.ext (Prod.mk.inj h).1 (reads i (Prod.mk.inj h).2)
  unfold localLoss
  rw [μ.given_split_of_factor other (x i),μ.given_split_of_factor other (y i)]
  linarith only [μ.given_le (block y (Finset.univ.erase i)) r]

omit [DecidableEq I] in
/-- A record readable by two different readers remains recoverable
from each with an entropy error bounded by the change in dependence. -/
theorem shared_loss {S : Type} {s : E → S} {i j : I} (diff : j ≠ i)
    (own : Function.FactorsThrough s (y i)) (other : Function.FactorsThrough s (y j)) :
    μ.given s (x i) ≤ μ.totalCorrelation y - μ.totalCorrelation x := by
  classical
  have k := μ.given_loss reads (s := s) i (fun _ _ h =>
    other ((block_eq _).mp h j (Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩)))
  rw [(μ.given_zero_iff _ _).mpr own,sub_zero] at k
  exact k.trans (μ.localLoss_le reads i)

omit [DecidableEq I] in
/-- Every group of at least two readers has literally the same common
part when refinement adds no total correlation. A singleton may acquire
new private distinctions. -/
theorem part_of_totalCorrelation (same : μ.totalCorrelation y ≤ μ.totalCorrelation x)
    {A : Finset I} (many : 1 < A.card) : part y A = part x A := by
  have fine : Function.FactorsThrough (part x A) (part y A) :=
    (universal y A _).mpr fun i hi _ _ e => visible x A hi (reads i e)
  have coarse : Function.FactorsThrough (part y A) (part x A) := by
    apply (universal _ _ _).mpr
    intro i hi
    obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne many i
    have le := μ.shared_loss reads ne (visible y A hi) (visible y A hj)
    apply (μ.given_zero_iff _ _).mp
    exact (le.trans (sub_nonpos.mpr same)).antisymm
      (sub_nonneg.mpr (μ.H_mono fun _ _ e => congrArg Prod.snd e))
  funext w
  ext v
  exact ⟨fun h => (part_eq_iff x A w v).mp (fine ((part_eq_iff y A w v).mpr h)),
    fun h => (part_eq_iff y A w v).mp (coarse ((part_eq_iff x A w v).mpr h))⟩

omit reads in
theorem predictive_part (x : (i : I) → E → X i) {A : Finset I} (many : 1 < A.card) :
    part (μ.predictive x) A = part x A :=
  (μ.part_of_totalCorrelation (μ.predictive_local x) (μ.predictive_total x).ge many).symm

end Rati.Condensation.Law
