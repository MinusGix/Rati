/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.OptimalComponent
import Rati.Condensation.ChargeOffset

/-!
# Two independent adjustments at every positive minimum

For either reader there is a pair of states which the other
reader confuses, and two labels that occur at both. Swapping
their assignments changes the first reader's conditional
surprise to first order. It leaves the other reader's entire
joint law with the label fixed.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {x : Bool → E → X}

theorem optimal_gain (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    (r : 0 < singleRate μ x) (i : Bool) :
    ν.given (x i ∘ p) s ≠ ν.given (x i ∘ p) (part x Finset.univ ∘ p) := by
  let j := part x Finset.univ
  have b (k : Bool) : μ.given j (x k) = 0 :=
    (μ.given_zero_iff _ _).mpr (visible x _ (Finset.mem_univ _))
  have u : tension ν (fun k => x k ∘ p) s = singleRate μ x :=
    le_antisymm ((tension_le_price _ h s).trans_eq o) (singleRate_le _ h _)
  have pin := ((pinned_iff x h s).mp u).1 i
  change ν.H s - ν.given s (x i ∘ p) = _ at pin
  intro eq
  have e : info μ x = μ.H j := by
    change ν.given _ _ = ν.given (x i ∘ p) (j ∘ p) at eq
    rw [h.given] at eq
    linarith only [eq,pin,ν.given_swap (x i ∘ p) s,h.H (x i),μ.given_swap (x i) j,b i]
  have low : singleRate μ x ≤ objective μ x j :=
    (singleRate_le x μ.push_id j).trans (tension_le _ _ _)
  rw [objective,b,b,e] at low
  exact r.not_ge (by simpa using low)

/-- A rectangle in the support, contained in one fibre of reader `!i`. -/
def Exchange (x : Bool → E → X) (p : F → E) (s : F → S) (i : Bool) (a b c d : F) :=
  p a = p b ∧ p c = p d ∧ s a = s c ∧ s b = s d ∧ x (!i) (p a) = x (!i) (p c)

def bill (ν : Law F) (x : Bool → E → X) (p : F → E) (s : F → S) (i : Bool) :=
  ν.charge (x i ∘ p) s

omit [Fintype E] in
theorem bill_eq {a b : F} {i : Bool} (l : s a = s b) (t : x i (p a) = x i (p b)) :
    bill ν x p s i a = bill ν x p s i b := by
  simp only [bill,charge,comp_apply,l,t]

private theorem propagate (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    {i : Bool} (flat : ∀ a b c d, Exchange x p s i a b c d →
      bill ν x p s i a - bill ν x p s i b = bill ν x p s i c - bill ν x p s i d)
    {u v : F} (same : p u = p v) (t : E) (j : part x Finset.univ (p u) = part x Finset.univ t) :
    ∃ a b, p a = t ∧ p b = t ∧ s a = s u ∧ s b = s v ∧
      bill ν x p s i a - bill ν x p s i b = bill ν x p s i u - bill ν x p s i v := by
  have path := (part_eq_iff _ _ _ _).mp j
  clear j
  unfold Linked at path
  induction path with
  | refl => exact ⟨u,v,rfl,same.symm,rfl,rfl,rfl⟩
  | @tail z t _ edge ih =>
    obtain ⟨k,_,e⟩ := edge
    obtain ⟨a,b,fa,fb,ga,gb,w⟩ := ih
    obtain ⟨y,rfl⟩ := h.surjective t
    obtain ⟨c,fc,gc⟩ := optimal_support h o k (u:=a) (v:=y) (by rwa [fa])
    obtain ⟨d,fd,gd⟩ := optimal_support h o k (u:=b) (v:=y) (by rwa [fb])
    refine ⟨c,d,fc,fd,gc.trans ga,gd.trans gb,Eq.trans ?_ w⟩
    rcases show k = i ∨ k = !i by cases i <;> cases k <;> simp with rfl | rfl
    · rw [bill_eq (ν:=ν) (x:=x) (p:=p) (i:=k) gc (by rw [fc,fa,e]),
        bill_eq (ν:=ν) (x:=x) (p:=p) (i:=k) gd (by rw [fd,fb,e])]
    exact flat c d a b ⟨fc.trans fd.symm,fa.trans fb.symm,gc,gd,by rw [fc,fa,e]⟩

theorem optimal_exchange (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    (r : 0 < singleRate μ x) (i : Bool) :
    ∃ a b c d, Exchange x p s i a b c d ∧
      bill ν x p s i a - bill ν x p s i b ≠ bill ν x p s i c - bill ν x p s i d := by
  by_contra! flat
  apply optimal_gain h o r i
  have read : FactorsThrough (part x Finset.univ ∘ p) s :=
    optimal_reads h o fun k _ _ e => visible x _ (Finset.mem_univ k) e
  apply ν.given_eq_of_read _ read
  intro l u v e
  change part x _ (p u) = part x _ (p v) at e
  have avail (a b w : F) (k : part x Finset.univ (p a) = part x Finset.univ (p b))
      (g : s w = s b) : ∃ y, p y = p w ∧ s y = s a :=
    (optimal_component h o a (p w)).mpr (k.trans (read g.symm))
  obtain ⟨w,f,g⟩ := avail v u u e.symm rfl
  refine congrFun (ν.posterior_of_offset _ _ u v
    (bill ν x p s i u - bill ν x p s i w) ?_ ?_) l
  · intro z
    constructor
    · rintro ⟨a,k,rfl⟩
      obtain ⟨b,t,j⟩ := avail v u a e.symm k
      exact ⟨b,j,congrArg (x i) t⟩
    rintro ⟨a,k,rfl⟩
    obtain ⟨b,t,j⟩ := avail u v a e k
    exact ⟨b,j,congrArg (x i) t⟩
  intro a b k m eq
  obtain ⟨c,d,fc,fd,gc,gd,lm⟩ := propagate h o flat f.symm (p a) (read k.symm)
  have ca := bill_eq (ν:=ν) (x:=x) (i:=i) (p:=p) (gc.trans k.symm) (congrArg (x i) fc)
  have db := bill_eq (ν:=ν) (x:=x) (i:=i) (p:=p) (gd.trans (g.trans m.symm))
    ((congrArg (x i) fd).trans eq)
  rw [ca,db] at lm
  exact lm

end Rati.Condensation.TwoReader.Experiment
