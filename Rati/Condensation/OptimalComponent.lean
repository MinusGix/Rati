/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OptimalSupport
import Rati.Condensation.SupplementPrice
import Rati.Condensation.CommonPart

/-!
# Each optimal forecast label has exactly one component as its support

Publishing the common part costs each reader nothing. At the
optimum the three coordinates are tied, so even the joint cost
cannot fall. Thus the optimal label already gives the component.
The converse uses support propagation, including at price zero.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {u v : F} {t : ℝ}
    {x : Bool → E → X}
open Function

theorem common_charge {T : Type} (h : ν.Push μ p) (s : F → S) (t : F → T)
    (read : ∀ i, FactorsThrough t (x i ∘ p)) :
    let q := fun w => (t w,s w)
    tension ν (fun i => x i ∘ p) q ≤ price x h s ∧
      ν.given t s + residualInfo ν (fun i => x i ∘ p) q ≤ price x h s := by
  have b (i) : sideCost ν (fun i => x i ∘ p) s t i = 0 :=
    (ν.given_zero_iff _ _).mpr fun _ _ e => read i (congrArg Prod.fst e)
  simpa only [b,add_zero] using supplement_one x s t h

theorem common_stability {T : Type} (h : ν.Push μ p) (s : F → S) (t : F → T)
    (read : ∀ i, FactorsThrough t (x i ∘ p)) :
    ν.given t s ≤ price x h s ∧
      singleRate μ x * ν.given t s ≤ (price x h s - singleRate μ x) * info μ x := by
  obtain ⟨c,b⟩ := common_charge h s t read
  have j := (tension_slack x h c).2
  rw [info_pull h] at j
  exact ⟨(le_add_of_nonneg_right (residual_nonneg _ _ _)).trans b,
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr b) (singleRate_nonneg _ _)).trans j⟩

theorem optimal_reads {T : Type} (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    {t : F → T} (read : ∀ i, FactorsThrough t (x i ∘ p)) : FactorsThrough t s := by
  obtain ⟨c,b⟩ := common_charge h s t read
  rw [o] at b c
  have j := (tied_minimum x h (le_antisymm c (singleRate_le x h _))).2
  exact (ν.given_zero_iff t s).mp (le_antisymm (by linarith only [j,b]) (ν.given_nonneg _ _))

theorem optimal_component (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    (u : F) (z : E) :
    (∃ w, p w = z ∧ s w = s u) ↔ part x Finset.univ (p u) = part x Finset.univ z := by
  have read : FactorsThrough (part x Finset.univ ∘ p) s :=
    optimal_reads h o (fun i _ _ e => visible x _ (Finset.mem_univ i) e)
  constructor
  · rintro ⟨w,rfl,k⟩
    exact (read k).symm
  intro t
  have b := (part_eq_iff x Finset.univ _ _).mp t
  unfold Linked at b
  clear t
  induction b with
  | refl => exact ⟨u,rfl,rfl⟩
  | @tail a b _ l ih =>
    obtain ⟨i,_,e⟩ := l
    obtain ⟨w,rfl,k⟩ := ih
    obtain ⟨v,rfl⟩ := h.surjective b
    obtain ⟨y,g,j⟩ := optimal_support h o i (u := w) (v := v) e
    exact ⟨y,g,j.trans k⟩

end Rati.Condensation.TwoReader.Experiment
