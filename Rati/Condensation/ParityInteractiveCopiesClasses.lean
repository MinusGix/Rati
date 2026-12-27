/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesCount
import Rati.Condensation.ParityInteractiveCopiesBlackwell
import Rati.Learning.Decisions

/-!
# Representatives and maximal experiments at every noise
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

namespace Plan

open Disclosure

/-- Replace a split answer by the statistically equivalent
disagreement bit and keep just one order for simultaneous marks. -/
def representatives (n : Noise) : Finset Plan :=
  listFor (decide (n.p ≤ switchNoise.p)) (decide (switchNoise.p ≤ n.p))
    (decide (n.p ≤ heavy.limit.p)) (decide (n.p ≤ Disclosure.bit.limit.p)) false

theorem mem_representatives {n : Noise} {a : Plan} :
    a ∈ representatives n ↔ a ∈ plans n ∧ a.2.2 ≠ .split := by
  rcases a with ⟨x,y,m⟩
  cases m <;> simp [representatives,plans,listFor]

theorem antisymmetric {n : Noise} {a b : Plan} (x : a ∈ representatives n)
    (y : b ∈ representatives n) (d : dominates a b) (e : dominates b a) : a = b := by
  have f : ∀ a b : Plan, canonical a → canonical b → a.2.2 ≠ .split → b.2.2 ≠ .split →
      dominates a b → dominates b a → a = b := by decide +kernel
  obtain ⟨k,i⟩ := mem_representatives.mp x
  obtain ⟨l,j⟩ := mem_representatives.mp y
  exact f a b (mem.mp k).1 (mem.mp l).1 i j d e

theorem representative {n : Noise} {a : Plan} (x : a ∈ plans n) :
    ∃ b ∈ representatives n, dominates a b ∧ dominates b a := by
  rcases a with ⟨b,o,m⟩
  by_cases q : m = .split
  · subst m
    have u : Allowed n .split := (mem.mp x).2
    rw [allowed_iff] at u
    refine ⟨(b,o,.bit),mem_representatives.mpr ⟨mem.mpr ⟨.inl (by simp),?_⟩,by simp⟩,?_⟩
    · change Allowed n .bit
      rw [allowed_iff]
      exact ⟨u.1,u.2.trans order_limits.2.1.le⟩
    simp [dominates,Mode.covers]
  exact ⟨_,mem_representatives.mpr ⟨x,q⟩,by simp [dominates,Mode.covers]⟩

/-- Take a set of distinct representatives and keep its maximal elements. -/
def maximal (A : Finset Plan) := A.filter fun a => ∀ b ∈ A, dominates b a → b = a

def strongest (h b : Bool) : Mode → Bool
  | .full | .bit => true
  | .both => !b
  | .heavy => !b && h
  | .rare => !b && !h
  | _ => false

theorem strongest_list : ∀ l k h b,
    let S := listFor l k h b false
    maximal S = S.filter (fun a => strongest h b a.2.2) ∧
    (maximal S).card = (if l then 4 else 0) + (if k then if b then 4 else 6 else 0) := by
  decide +kernel

def classCount (n : Noise) :=
  if n.p < switchNoise.p then 4 else
  if n.p = switchNoise.p then 22 else
  if n.p ≤ Disclosure.bit.limit.p then 18 else
  if n.p ≤ heavy.limit.p then 14 else 10

def maximalCount (n : Noise) :=
  if n.p = switchNoise.p then 8 else if n.p ≤ Disclosure.bit.limit.p then 4 else 6

theorem counts (n : Noise) :
    (representatives n).card = classCount n ∧
    (maximal (representatives n)).card = maximalCount n := by
  obtain ⟨u,v,w,_⟩ := order_limits
  have s := u.trans v
  unfold representatives classCount maximalCount
  rw [count_list,(strongest_list _ _ _ _).2]
  rcases lt_trichotomy n.p switchNoise.p with l|e|k
  · simp [l,l.le,l.ne,l.not_ge,(l.trans s).le]
  · simp [e,s.le,(s.trans w).le]
  rcases le_or_gt n.p Disclosure.bit.limit.p with a|a
  · simp [k.le,k.not_ge,k.not_gt,k.ne',a,a.trans w.le]
  rcases le_or_gt n.p heavy.limit.p with b|b
  · simp [k.le,k.not_ge,k.not_gt,k.ne',a.not_ge,b]
  simp [k.le,k.not_ge,k.not_gt,k.ne',a.not_ge,b.not_ge]

end Plan

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
