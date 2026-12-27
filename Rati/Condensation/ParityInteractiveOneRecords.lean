/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneLaws
import Rati.Condensation.ParityInteractiveRows

/-!
# Private freedom at the one-message optimum
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D} {q : ℝ}

/-- Only a full bit leaves room for extra information at the sender. -/
def room (n : Noise) (q : ℝ) := if q = 1 then binEntropy n.p else 0

theorem Best.room_eq (h : Best n q) :
    Interactive.price n 1 - joint n.p q 0 = room n q := by
  rcases h with ⟨lo,rfl⟩|⟨hi,rfl⟩
  · rw [room,ite_eq_left rfl,before lo,joint_one,sub_zero]
  rw [room,ite_eq_right (mark_mem n).2.ne,after hi,marked,sub_self]

theorem Best.bound (h : Best n q) : room n q ≤ Interactive.price n 1 := by
  rw [← h.room_eq,sub_le_self_iff]
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · rw [joint_one]
  rw [marked]
  exact side_nn _ (Ioo_subset_Icc_self (mark_mem n))

/-- The possible senders, including their separate private allowances. -/
def Permitted (n : Noise) (μ : Law U) (ν : Law V) (f : World U V → S) (d : Bool → ℝ) :=
  ∃ q, Best n q ∧
    ((Test (Axis.ofMask μ) f q ∧ d false ≤ room n q ∧ d true = 0) ∨
     (Test (Axis.ofMask ν) (f ∘ Prod.swap) q ∧ d true ≤ room n q ∧ d false = 0))

/-- On any extension the receiver has no surplus. The sender may
keep extra entropy up to the whole price when sending a full bit.
At a partial mark the joint constraint forces both surpluses to zero. -/
theorem records_iff (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) {f : World U V → S}
    (k : Transcript 1 f) (m : ∀ w z, a Finset.univ w = a Finset.univ z ↔ f (proj w) = f (proj z)) :
    worst ρ (fun i => obs i ∘ proj) a = Interactive.price n 1 ↔
      Permitted n μ ν f (privateSurplus ρ (fun i => obs i ∘ proj) a) := by
  let x := fun i => obs i ∘ proj
  let d := privateSurplus ρ x a
  have p (i) : 0 ≤ d i := surplus_nonneg ρ x a i
  have l := worst_le_iff ρ dec (Interactive.price n 1)
  dsimp only at l
  rw [sharedCosts_eq push m] at l
  have lo : Interactive.price n 1 ≤ worst ρ x a := by
    have e : excesses ρ x a ∈ (Interactive.protocol 1).available n μ ν :=
      ⟨_,_,ρ,proj,_,a,push,dec,⟨_,_,k,m⟩,rfl⟩
    exact (Interactive.minimum n 1).2 ⟨_,(Interactive.protocol 1).of_available e,rfl⟩
  have z : ∀ p, side p 0 = 0 := by simp [side]
  have al {q} (b : Best n q) (t : Test (Axis.ofMask μ) f q) :
      worst ρ x a ≤ Interactive.price n 1 ↔ d false ≤ room n q ∧ d true = 0 := by
    rw [l,t.costs n (Axis.ofMask ν)]
    dsimp only [markCosts]
    rw [z,sub_zero,b.spent,sub_self,b.room_eq]
    constructor
    · rintro ⟨_,h,g⟩
      exact ⟨(le_add_of_nonneg_right (p true)).trans g,h.antisymm (p true)⟩
    rintro ⟨g,h⟩
    exact ⟨g.trans b.bound,h.le,(congrArg (d false + ·) h).trans_le (by rwa [add_zero])⟩
  have ar {q} (b : Best n q) (t : Test (Axis.ofMask ν) (f ∘ Prod.swap) q) :
      worst ρ x a ≤ Interactive.price n 1 ↔ d true ≤ room n q ∧ d false = 0 := by
    have e := t.costs n (Axis.ofMask μ)
    rw [tableCosts_swap,Prod.mk.injEq,Prod.mk.injEq] at e
    rw [l,e.1,e.2.1,e.2.2]
    dsimp only [markCosts]
    rw [z,sub_zero,b.spent,sub_self,b.room_eq]
    constructor
    · rintro ⟨h,_,g⟩
      exact ⟨(le_add_of_nonneg_left (p false)).trans g,h.antisymm (p false)⟩
    rintro ⟨g,h⟩
    exact ⟨h.le,g.trans b.bound,(congrArg (· + d true) h).trans_le (by rwa [zero_add])⟩
  constructor
  · intro e
    obtain ⟨q,b,t|t⟩ := shared push dec k m e
    · exact ⟨q,b,.inl ⟨t,(al b t).mp e.le⟩⟩
    exact ⟨q,b,.inr ⟨t,(ar b t).mp e.le⟩⟩
  rintro ⟨q,b,⟨t,h⟩|⟨t,h⟩⟩
  · exact ((al b t).mpr h).antisymm lo
  exact ((ar b t).mpr h).antisymm lo

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
