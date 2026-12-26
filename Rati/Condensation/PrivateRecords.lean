/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RefinementGain

/-!
# The exact cost of adding private information to a code
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {Y : I → Type} {Z : Finset I → Type}
    (μ : Law E) (y : (i : I) → E → Y i) (a : (B : Finset I) → E → Z B)

/-- Keep every old record. Store each new observation privately as well. -/
def addPrivate (B : Finset I) (w : E) :=
  (a B w,fun i => if B = {i} then some (y i w) else none)

omit [Fintype E] in
theorem addPrivate_decodes : Decodes y (addPrivate y a) := by
  intro i u v e
  have k := (block_eq _).mp e {i} (mem_cone.mpr (Finset.Subset.refl _))
  simpa [addPrivate] using congrFun (congrArg Prod.snd k) i

omit [Fintype I] [Fintype E] in
theorem addPrivate_shared {B : Finset I} (ne : ∀ i, B ≠ {i}) (w : E) :
    addPrivate y a B w = (a B w,fun _ => none) := by simp [addPrivate,ne]

omit [Fintype I] in
private theorem joint_unchanged (G : Family I) (ne : ∀ i, {i} ∉ G) :
    μ.joint (addPrivate y a) G = μ.joint a G := by
  apply μ.H_congr
  intro u v
  rw [block_eq,block_eq]
  constructor
  · exact fun h B hb => congrArg Prod.fst (h B hb)
  intro h B hb
  have m (i : I) : B ≠ {i} := fun e => ne i (e ▸ hb)
  rw [addPrivate_shared y a m,addPrivate_shared y a m,h B hb]

private theorem strict_cone {B : Finset I} (h : B.Nonempty) :
    μ.joint (addPrivate y a) ((cone B).erase B) = μ.joint a ((cone B).erase B) := by
  apply joint_unchanged
  intro i hi
  obtain ⟨ne,sub⟩ := Finset.mem_erase.mp hi
  exact ne (Finset.eq_of_subset_of_card_le (mem_cone.mp sub) (by
    rw [Finset.card_singleton]
    exact Finset.card_pos.mpr h)).symm

private theorem private_cone (i : I) :
    μ.joint (addPrivate y a) (cone {i}) =
      μ.H (fun w => (y i w,block a (cone {i}) w)) := by
  apply μ.H_congr
  intro u v
  rw [Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨addPrivate_decodes y a i h,(block_eq _).mpr fun B hb =>
      congrArg Prod.fst ((block_eq _).mp h B hb)⟩
  intro h
  refine (block_eq _).mpr fun B hb => Prod.ext ((block_eq _).mp h.2 B hb) ?_
  funext j
  by_cases e : B = {j}
  · have same : i = j := by simpa [e] using hb
    subst j
    simp [addPrivate,e,h.1]
  simp [addPrivate,e]

private theorem extra_charge {B : Finset I} (h : B.Nonempty) :
    (μ.profile (addPrivate y a)).charge B = (μ.profile a).charge B +
      ∑ i, if B = {i} then μ.given (y i) (block a (cone {i})) else 0 := by
  change μ.joint (addPrivate y a) (cone B) - μ.joint (addPrivate y a) ((cone B).erase B) =
    μ.joint a (cone B) - μ.joint a ((cone B).erase B) + _
  rw [μ.strict_cone y a h]
  by_cases one : ∃ i, B = {i}
  · obtain ⟨i,rfl⟩ := one
    rw [private_cone]
    simp only [Finset.singleton_inj,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,given,joint]
    ring
  have ne := not_exists.mp one
  have no (i : I) : {i} ∉ cone B := fun e =>
    ne i (Finset.eq_of_subset_of_card_le (mem_cone.mp e) (by
      rw [Finset.card_singleton]
      exact Finset.card_pos.mpr h))
  simp [joint_unchanged μ y a _ no,ne]

/-- The exact price paid on every group is the sum, over that group,
of the uncertainty remaining after reading the old incident slots. -/
theorem score_addPrivate (A : Finset I) :
    μ.score (addPrivate y a) A = μ.score a A +
      ∑ i ∈ A, μ.given (y i) (block a (cone {i})) := by
  have h := Finset.sum_congr (s₁ := touch A) rfl
    (fun B hb => μ.extra_charge y a ((upper_touch A B hb).1))
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := touch A)] at h
  rw [score,Rank.cost,h]
  simp [score,Rank.cost]

variable {X : I → Type} {x : (i : I) → E → X i} {a}

/-- Any newly shared dependence gives an upper bound on the increase
of every excess. The old shared slots keep exactly their old values. -/
theorem excess_addPrivate (dec : Decodes x a) (A : Finset I) :
    μ.score (addPrivate y a) A - μ.joint y A ≤
      μ.score a A - μ.joint x A + μ.correlationGain x y A := by
  have b := Finset.sum_le_sum (s := A) fun i _ => μ.given_le (y i) (dec i)
  rw [score_addPrivate,correlationGain]
  linarith only [b]

variable {μ} {F : Type} [Fintype F] {ν : Law F} {p : F → E}

/-- Even when a refinement adds dependence, its total correlation
increment pays for any increase in minimum excess. Equivalently the
saving over entirely private records cannot decrease. -/
theorem bestExcess_refinement_bound (push : ν.Push μ p)
    {z : (i : I) → F → Y i} (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (z i)) :
    ν.bestExcess z ≤ μ.bestExcess x + (ν.totalCorrelation z - μ.totalCorrelation x) := by
  rw [← push.bestExcess x,← push.totalCorrelation x]
  let v := fun i => x i ∘ p
  obtain ⟨D,_,ρ,q,_,a,_,h,dec,cost⟩ := ν.bestExcess_attained v
  let t := fun i => z i ∘ q
  have r : ∀ i, Function.FactorsThrough (v i ∘ q) (t i) := fun i _ _ e => reads i e
  refine ((addPrivate_decodes t a).bestExcess_le (obs := z) h).trans ?_
  apply (overrun_le_iff _).mpr
  intro A
  have b := ρ.excess_addPrivate t dec A
  have g := ρ.gain_mono r (Finset.subset_univ A)
  rw [ρ.gain_full r,h.totalCorrelation v,show ρ.totalCorrelation t = _ from
    h.totalCorrelation z] at g
  rw [h.joint v,show ρ.joint t A = _ from h.joint z A] at b
  have l := (overrun_le_iff _).mp cost.le A
  change _ ≤ _ + (ν.bestExcess v + (ν.totalCorrelation z - ν.totalCorrelation v))
  linarith only [l,b,g]

theorem bestExcess_of_totalCorrelation (push : ν.Push μ p)
    {z : (i : I) → F → Y i} (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (z i))
    (same : ν.totalCorrelation z ≤ μ.totalCorrelation x) :
    ν.bestExcess z ≤ μ.bestExcess x :=
  (bestExcess_refinement_bound push reads).trans
    (add_le_of_nonpos_right (sub_nonpos.mpr same))

end Rati.Condensation.Law
