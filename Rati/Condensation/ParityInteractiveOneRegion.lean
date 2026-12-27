/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneLaws
import Rati.Condensation.ParityInteractiveRows
import Rati.Condensation.ParityParallelVisible

/-!
# All three budgets for a single public message on fixed laws
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable {U V S : Type} [Fintype U] [Fintype V]
  {μ : Law U} {ν : Law V} {n : Noise} {q r : ℝ}

/-- Reveal zero or one on separate events of the sending mask.
The receiving mask has no effect on these costs. -/
def charges (n : Noise) (q r : ℝ) := revealCosts n q r 0 0

theorem realize (n : Noise) (ν : Law V) (h : CanReveal μ q r) :
    ∃ f : World U V → Option Bool, Function.FactorsThrough f Prod.fst ∧
      Transcript 1 f ∧ tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) f = charges n q r := by
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,_⟩ := h
  let a := fun _ : V => false
  let s := reveal u v ∘ (Prod.fst : World U V → Bool × U)
  refine ⟨s,fun _ _ e => congrArg (reveal u v) e,?_,?_⟩
  · exact .left (.stop (s := fun _ => ()) (fun _ _ => rfl)) (fun _ => reveal u v)
      (by simp [s])
  have e : ν.mass a true = 0 := by simp [a,Law.mass]
  refine (tableCosts_congr n (Axis.ofMask μ) (Axis.ofMask ν)
    (t := Parallel.send (reveal u v) (reveal a a)) ?_).trans ?_
  · simp [s,Parallel.send,reveal,a]
  rw [realize_reveals,e,charges]

private theorem zero_rate {x : ℝ} (h : Weak.HasEvent ν x) (b : side n.p x ≤ 0) : x = 0 := by
  obtain ⟨a,c⟩ := event_bounds h
  exact a.eq_or_lt.elim Eq.symm fun l => ((side_positive n ⟨l,c⟩).not_ge b).elim

/-- Every alphabet reduces to the same three possible labels for
all three budgets, with the two original private laws left in place. -/
theorem reduce_left {f : World U V → S} (n : Noise) (μ : Law U) (ν : Law V)
    (h : Function.FactorsThrough f Prod.fst) :
    ∃ q r, CanReveal μ q r ∧ charges n q r ≤
      tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) f := by
  obtain ⟨i⟩ := μ.nonempty
  obtain ⟨j⟩ := ν.nonempty
  have : Nonempty S := ⟨f ((false,i),(false,j))⟩
  obtain ⟨u,rfl⟩ := (Function.factorsThrough_iff f).mp h
  let v := fun _ : Bool × V => ()
  have e := tableCosts_congr n (Axis.ofMask μ) (Axis.ofMask ν)
    (s := Parallel.send u v) (t := u ∘ Prod.fst) (by simp [Parallel.send,v])
  obtain ⟨q,r,s,t,a,b,k⟩ := reveal_iff.mp ⟨_,Parallel.sent n μ ν u v,e.le⟩
  have z : revealPrice n.p s t ≤ 0 := k.1.trans_eq
    (((Axis.table n (Axis.ofMask μ) (Axis.ofMask ν)).given_zero_iff _ _).mpr h)
  obtain ⟨l,g⟩ := side_le_reveal n b
  obtain rfl := zero_rate b.1 (l.trans z)
  obtain rfl := zero_rate b.2.1 (g.trans z)
  exact ⟨q,r,a,k⟩

/-- Two event probabilities on either one of the prescribed masks
characterize the entire budget region. -/
theorem feasible_iff {z : ℝ × ℝ × ℝ} :
    (∃ w ∈ (Interactive.protocol 1).available n μ ν, w ≤ z) ↔
      (∃ q r, CanReveal μ q r ∧ charges n q r ≤ z) ∨
      (∃ q r, CanReveal ν q r ∧ charges n q r ≤ (z.2.1,z.1,z.2.2)) := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,push,dec,⟨S,f,h,e⟩,rfl⟩,l⟩
    have b := (Protocol.table_le push dec e).trans l
    rcases Transcript.one h with a|a
    · obtain ⟨q,r,k,u⟩ := reduce_left n μ ν a
      exact .inl ⟨q,r,k,u.trans b⟩
    have rev : Function.FactorsThrough (f ∘ Prod.swap) Prod.fst := fun _ _ eq => a eq
    obtain ⟨q,r,k,u⟩ := reduce_left n ν μ rev
    rw [tableCosts_swap] at u
    exact .inr ⟨q,r,k,u.trans ⟨b.2.1,b.1,b.2.2⟩⟩
  rintro (⟨q,r,a,h⟩|⟨q,r,a,h⟩)
  · obtain ⟨f,_,k,e⟩ := realize n ν a
    exact ⟨_,(Interactive.protocol 1).sent n μ ν f ⟨_,_,k,fun _ _ => Iff.rfl⟩,e.trans_le h⟩
  obtain ⟨f,_,k,e⟩ := realize n μ a
  refine ⟨_,(Interactive.protocol 1).sent n μ ν (f ∘ Prod.swap)
    ⟨_,_,k.swap,fun _ _ => Iff.rfl⟩,?_⟩
  rw [tableCosts_swap,e]
  exact ⟨h.2.1,h.1,h.2.2⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
