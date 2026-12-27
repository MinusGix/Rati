/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveRecords

/-!
# Exact mask requirements at every public depth
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {n : Noise} {U V : Type} [Fintype U] [Fintype V]
  {μ : Law U} {ν : Law V} {d : ℕ}

private theorem from_reply (h : Dialogue.Attains n μ ν) :
    ∃ (S : Type) (f : World U V → S), EitherOrder n (Axis.ofMask μ) (Axis.ofMask ν) f := by
  obtain ⟨_,⟨_,_,_,_,_,_,push,dec,k,rfl⟩,e⟩ := h
  obtain ⟨⟨S,f,p,_⟩,_⟩ := (optimal_records_iff push dec (exchange k)).mp e
  exact ⟨_,_,p⟩

theorem EitherOrder.swap {I J S : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {f : I × J → S} (k : EitherOrder n x y f) :
    EitherOrder n y x (f ∘ Prod.swap) := by
  obtain ⟨q,r,h,k⟩ := k
  exact ⟨q,r,h,k.symm⟩

private theorem send {S : Type} {f : World U V → S} (a : 2 ≤ d)
    (k : EitherOrder n (Axis.ofMask μ) (Axis.ofMask ν) f) :
    ∃ z ∈ (protocol d).available n μ ν, maxExcess z = Dialogue.value n :=
  ⟨_,(protocol d).sent n μ ν f ⟨_,_,k.two.mono a,fun _ _ => Iff.rfl⟩,k.price⟩

/-- No extra turns can compensate for a missing optimal event
probability, even if there is no bound on the message alphabets. -/
theorem laws_iff :
    (∃ z ∈ (protocol d).available n μ ν, maxExcess z = Dialogue.value n) ↔
    2 ≤ d ∧ (Dialogue.Attains n μ ν ∨ Dialogue.Attains n ν μ) := by
  constructor
  · rintro ⟨z,h,e⟩
    have u := (minimum n d).2 ⟨z,(protocol d).of_available h,rfl⟩
    have l := (collapse n).symm.trans_le (lower_price n d)
    refine ⟨(reply_iff n).mp ((u.trans_eq e).antisymm l),?_⟩
    obtain ⟨_,_,_,_,_,_,push,dec,k,rfl⟩ := h
    obtain ⟨⟨S,f,⟨q,r,w,g⟩,_⟩,_⟩ := (optimal_records_iff push dec k).mp e
    rcases g with g|g
    · exact Or.inl (Dialogue.optimal_iff.mpr ⟨q,r,w,Ordered.events g⟩)
    exact Or.inr (Dialogue.optimal_iff.mpr ⟨q,r,w,Ordered.events g⟩)
  rintro ⟨a,h|h⟩
  · obtain ⟨_,_,k⟩ := from_reply h
    exact send a k
  obtain ⟨_,_,k⟩ := from_reply h
  exact send a k.swap

/-- A version involving only the probabilities of two local events.
At and below the switch the reply may use the certain event. -/
theorem events_iff :
    (∃ z ∈ (protocol d).available n μ ν, maxExcess z = Dialogue.value n) ↔
    2 ≤ d ∧ ∃ q r, Dialogue.Wins n q r ∧
      ((Weak.HasEvent μ q ∧ Weak.HasEvent ν r) ∨
       (Weak.HasEvent ν q ∧ Weak.HasEvent μ r)) := by
  rw [laws_iff,Dialogue.optimal_iff,Dialogue.optimal_iff]
  constructor
  · rintro ⟨k,⟨q,r,w,e⟩|⟨q,r,w,e⟩⟩
    · exact ⟨k,q,r,w,Or.inl e⟩
    exact ⟨k,q,r,w,Or.inr e⟩
  rintro ⟨k,q,r,w,e|e⟩
  · exact ⟨k,Or.inl ⟨q,r,w,e⟩⟩
  exact ⟨k,Or.inr ⟨q,r,w,e⟩⟩

end Rati.Condensation.NoisyParity.Masks.Interactive
