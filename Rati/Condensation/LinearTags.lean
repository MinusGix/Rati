/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SubsetSums
import Rati.Condensation.TupleMoments

/-!
# Independent tags from a uniform word

Add and subtract rows outside each selected tuple to adjust all
the tags without disturbing the input letters there. The resulting
additive map onto the joint tuple sends uniform inputs to uniform
outputs. The alphabet ring need not be a field.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

namespace SubsetSums

variable {R G : Type} [Ring R] [AddCommGroup G] [Module R G]
    {n k r : ℕ} {s : Finset (Fin n)} {a : Table n G}

def linear (a : Table n G) (x : Fin n → R) (i : Fin n) :=
  ∑ j, x j • a j i

theorem linear_add (a : Table n G) (x y : Fin n → R) :
    linear a (x + y) = linear a x + linear a y := by
  funext i
  simp [linear,add_smul,Finset.sum_add_distrib]

def mark (R : Type) [Ring R] (u : Outside s) (i : Fin n) : R :=
  if i ∈ u.val then 1 else 0

theorem mark_off (u : Outside s) (i : s) : mark R u i = 0 :=
  ite_eq_right fun e => (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp u.property) e)).2 i.property

theorem linear_mark (a : Table n G) (R : Type) [Ring R] [Module R G] (u : Outside s)
    (i : s) : linear a (mark R u) i = sums s a u i := by
  simp [linear,mark,ite_smul,sums]

def pair (a : Table n G) (x : Fin n → R) (i : Fin n) := (x i,linear a x i)

theorem Covers.prescribe (h : Covers r a) (s : Positions n r) (b : s.val → R × G) :
    ∃ x, ∀ i : s.val, pair a x i = b i := by
  let z := fun i => if p : i ∈ s.val then (b ⟨i,p⟩).1 else 0
  obtain ⟨u,v,e⟩ := h s (fun i => (b i).2 - linear a z i)
  let y := mark R u - mark R v
  refine ⟨z + y,fun i => Prod.ext ?_ ?_⟩
  · simp [pair,y,mark_off,z,i.property]
  have c : linear a y = linear a (mark R u) - linear a (mark R v) := by
    funext i
    simp [linear,y,sub_smul,Finset.sum_sub_distrib]
  change linear a (z + y) i = _
  rw [linear_add,c,Pi.add_apply,Pi.sub_apply,linear_mark,linear_mark]
  change _ + (sums s.val a u - sums s.val a v) i = _
  rw [e,add_sub_cancel]

theorem Covers.onto (h : Covers r a) {j : Fin k → Fin n} (p : Injective j) (l : k ≤ r) :
    Surjective (view j ∘ pair (R := R) a) := by
  classical
  let A := Finset.univ.image j
  have t : A.card ≤ min n r := le_min (A.card_le_univ.trans_eq (Fintype.card_fin _))
    ((view_card j).trans l)
  obtain ⟨s,u,_,b⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) t (by simp)
  intro y
  let i : Fin k → s := fun m => ⟨j m,u (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have e : Injective i := fun _ _ h => p (congrArg Subtype.val h)
  obtain ⟨z,g⟩ := h.prescribe ⟨s,b⟩ (extend i y (fun _ => 0))
  exact ⟨z,funext fun m => (g (i m)).trans (e.extend_apply y _ m)⟩

theorem Covers.tuples [Fintype R] [Fintype G] {μ : Law R} {κ : Law G}
    (h : Covers r a) (u : μ.IsUniform) (v : κ.IsUniform) :
    Tuples (μ.iid n) (pair a) (μ.prod κ) id r := by
  intro k j l t b
  have e (x y : Fin n → R) :
      view j (pair a (x + y)) = view j (pair a x) + view j (pair a y) := by
    funext i
    simp [view,pair,linear_add,Prod.mk_add_mk]
  exact ((u.iid n).push_add ((u.prod v).iid k) e (h.onto l t) b).trans
    (((μ.prod κ).iid k).push_id b).symm

end SubsetSums

end Rati.Condensation.Law.Marginal
