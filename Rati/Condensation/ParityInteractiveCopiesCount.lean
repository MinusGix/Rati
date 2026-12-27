/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPlan
import Rati.Condensation.ParityInteractiveCopiesPhase
import Rati.Condensation.ParityInteractiveCopiesExact

/-!
# Counting the optimal partitions at every noise
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

namespace Plan

/-- The five independent switches say which family's replies are
available. This finite count has no real-number arithmetic in it. -/
def listFor (l k h b s : Bool) : Finset Plan :=
  Finset.univ.filter fun a => canonical a ∧
    (match a.2.2 with
      | .full => l
      | .stop | .both | .rare => k
      | .heavy => k && h
      | .bit => k && b
      | .split => k && s) = true

theorem count_list :
    ∀ l k h b s, (listFor l k h b s).card =
      (if l then 4 else 0) + (if k then
        10 + (if h then 4 else 0) + (if b then 4 else 0) + (if s then 4 else 0) else 0) := by
  decide +kernel

open Disclosure

def plans (n : Noise) : Finset Plan :=
  listFor (decide (n.p ≤ switchNoise.p)) (decide (switchNoise.p ≤ n.p))
    (decide (n.p ≤ heavy.limit.p)) (decide (n.p ≤ Disclosure.bit.limit.p))
    (decide (n.p ≤ split.limit.p))

theorem mem {n : Noise} {a : Plan} : a ∈ plans n ↔ canonical a ∧ Allowed n a.2.2 := by
  rcases a with ⟨x,y,m⟩
  cases m <;> simp [plans,listFor,allowed_iff]

def count (n : Noise) :=
  if n.p < switchNoise.p then 4 else
  if n.p = switchNoise.p then 26 else
  if n.p ≤ split.limit.p then 22 else
  if n.p ≤ Disclosure.bit.limit.p then 18 else
  if n.p ≤ heavy.limit.p then 14 else 10

theorem card (n : Noise) : (plans n).card = count n := by
  obtain ⟨s,b,h,_⟩ := order_limits
  unfold plans count
  rw [count_list]
  rcases lt_trichotomy n.p switchNoise.p with l|e|k
  · simp [l,l.le,l.not_ge]
  · simp [e,s.le,(s.trans b).le,((s.trans b).trans h).le]
  have t := k.le
  simp only [k.not_gt,k.ne',k.not_ge,t,decide_false,decide_true,ite_false,ite_true]
  rcases le_or_gt n.p split.limit.p with a|a
  · simp [a,a.trans b.le,a.trans (b.trans h).le]
  rcases le_or_gt n.p Disclosure.bit.limit.p with c|c
  · simp [a.not_ge,c,c.trans h.le]
  rcases le_or_gt n.p heavy.limit.p with d|d
  · simp [a.not_ge,c.not_ge,d]
  simp [a.not_ge,c.not_ge,d.not_ge]

end Plan

open Plan

variable {n : Noise} {μ : Law Bool} {r : Bool} {S : Type} {s : World Bool Bool → S}

theorem catalogue (a : μ.p r = rate n) :
    Form n μ s ↔ ∃ t ∈ plans n, ∀ w z, s w = s z ↔ say r t w = say r t z := by
  constructor
  · rintro (⟨⟨i,b⟩,c,m,k,e⟩|⟨⟨i,b⟩,c,m,k,e⟩)
    · obtain rfl : b = r := face_unique c a
      exact ⟨(i,false,m),Plan.mem.mpr ⟨.inr rfl,k⟩,e⟩
    obtain rfl : b = r := face_unique c a
    have v (w z) : s w = s z ↔ say b (i,true,m) w = say b (i,true,m) z :=
      e w.swap z.swap
    by_cases p : m = .both
    · subst m
      exact ⟨(i,false,.both),Plan.mem.mpr ⟨.inr rfl,k⟩,fun w z =>
        (v w z).trans (normalize b i w z)⟩
    exact ⟨(i,true,m),Plan.mem.mpr ⟨.inl p,k⟩,v⟩
  rintro ⟨⟨i,b,m⟩,k,e⟩
  have ok := (Plan.mem.mp k).2
  cases b
  · exact .inl ⟨(i,r),a,m,ok,e⟩
  exact .inr ⟨(i,r),a,m,ok,fun w z => e w.swap z.swap⟩

/-- Equality relations on the sixteen worlds, forgetting the names
of output symbols and retaining every distinction in the transcript. -/
def partitions (n : Noise) (μ : Law Bool) : Set (Setoid (World Bool Bool)) :=
  {p | ∃ (S : Type) (s : World Bool Bool → S) (d : ℕ),
    Transcript d s ∧ maxExcess (raw n μ s) = value n ∧ p = Setoid.ker s}

theorem partitions_eq (a : μ.p r = rate n) :
    partitions n μ = (fun t => Setoid.ker (say r t)) '' (plans n : Set Plan) := by
  ext p
  constructor
  · rintro ⟨S,s,d,h,k,rfl⟩
    obtain ⟨t,v,e⟩ := (catalogue a).mp ((optimal_iff h).mp k)
    exact ⟨t,v,Setoid.ext fun w z => (e w z).symm⟩
  rintro ⟨t,v,rfl⟩
  have f := (catalogue (s := say r t) a).mpr ⟨t,v,fun _ _ => Iff.rfl⟩
  exact ⟨_,_,2,f.two,f.price,rfl⟩

/-- Exact number of optimal partitions on any binary law with the
required face. Both orders are included and duplicate protocols are
counted only once. Each cutoff keeps the mode at its endpoint. -/
theorem partition_count (a : μ.p r = rate n) : (partitions n μ).ncard = count n := by
  have h : Set.InjOn (fun t => Setoid.ker (say r t)) (plans n : Set Plan) := by
    intro u hu v hv e
    apply no_duplicates r u v (Plan.mem.mp hu).1 (Plan.mem.mp hv).1
    intro w z
    exact Iff.of_eq (congrArg (fun p : Setoid (World Bool Bool) => p.r w z) e)
  rw [partitions_eq a,h.ncard_image,ncard_coe_finset,card]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
