/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextDynamic

/-!
# When does a coarsest feasible record exist?

A coarsest record must merge every pair that *any* feasible record merges.
Such a record exists exactly when every two feasible records admit a common
feasible coarsening. The input and query types can be infinite.

The nontrivial implication uses a finite obstruction on a single terminal
support. When a coarsest record does not exist, finitely many individually
possible mergers already force some lasting price difference.
-/

namespace Rati.Bridge.RestrictedContext

open Rati.LogicalInduction

variable {X Z H : Type} (v : H → X × Z → ℚ) (streams : Set (WorldStream H))

/-- Some feasible representation can identify the two inputs. -/
def CanMerge (x y : X) : Prop :=
  ∃ (M : Type) (store : X → M), SupportsOn store v streams ∧ store x = store y

/-- One feasible representation can forget every distinction that can be
forgotten by any other feasible representation. -/
def HasCoarsest : Prop :=
  ∃ (M : Type) (store : X → M), SupportsOn store v streams ∧
    ∀ (N : Type) (other : X → N), SupportsOn other v streams →
      Function.FactorsThrough store other

/-- Any two feasible representations have a common feasible coarsening. -/
def JointlyCoarsenable : Prop :=
  ∀ (A B : Type) (a : X → A) (b : X → B),
    SupportsOn a v streams → SupportsOn b v streams →
    ∃ (C : Type) (c : X → C), SupportsOn c v streams ∧
      Function.FactorsThrough c a ∧ Function.FactorsThrough c b

/-- The equivalence closure of all possible identifications gives the
unique candidate, up to re-encoding. -/
theorem coarsest_iff :
    HasCoarsest v streams ↔ SupportsOn (Quot.mk (CanMerge v streams)) v streams := by
  constructor
  · rintro ⟨M,store,ok,least⟩ W hW
    have eq (x y : X) (h : CanMerge v streams x y) : store x = store y := by
      obtain ⟨N,other,h,hit⟩ := h
      exact least N other h hit
    obtain ⟨P,safe,read⟩ := ok W hW
    exact ⟨P,safe,fun n z _ _ hit => read n z (congrArg (Quot.lift store eq) hit)⟩
  intro ok
  exact ⟨_,_,ok,fun N other h _ _ hit => Quot.sound ⟨N,other,h,hit⟩⟩

variable [Finite H]

/-- Positive balancing for a quotient needs only its generating pairs. -/
theorem quotient_iff (r : X → X → Prop) :
    SupportsOn (Quot.mk r) v streams ↔
    ∀ W ∈ streams, ∃ μ : H → ℚ, (∀ w ∈ W.limit, 0 < μ w) ∧
      ∀ x y, r x y → ∀ z, aggregate v W.limit μ (x,z) = aggregate v W.limit μ (y,z) := by
  rw [supports_iff]
  constructor
  · intro ok W hW
    obtain ⟨μ,pos,read⟩ := ok W hW
    exact ⟨μ,pos,fun _ _ hit z => read z (Quot.sound hit)⟩
  intro ok W hW
  obtain ⟨μ,pos,h⟩ := ok W hW
  exact ⟨μ,pos,fun z _ _ hit => congrArg
    (Quot.lift (fun x => aggregate v W.limit μ (x,z)) (fun a b h' => h a b h' z)) hit⟩

/-- A pair can be merged iff each terminal support has a positive
weighting balancing all continuations of this pair. -/
theorem canMerge_iff (x y : X) :
    CanMerge v streams x y ↔
    ∀ W ∈ streams, ∃ μ : H → ℚ, (∀ w ∈ W.limit, 0 < μ w) ∧
      ∀ z, aggregate v W.limit μ (x,z) = aggregate v W.limit μ (y,z) := by
  constructor
  · rintro ⟨M,store,ok,hit⟩ W hW
    obtain ⟨μ,pos,read⟩ := (supports_iff _ _ _).mp ok W hW
    exact ⟨μ,pos,fun z => read z hit⟩
  intro ok
  let r := fun a b => a = x ∧ b = y
  refine ⟨Quot r,Quot.mk r,(quotient_iff _ _ r).mpr ?_,Quot.sound ⟨rfl,rfl⟩⟩
  intro W hW
  obtain ⟨μ,pos,h⟩ := ok W hW
  refine ⟨μ,pos,?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  exact h

/-- Failure of a coarsest representation has a witness among at most
one individually possible identification per surviving world in total. -/
theorem no_coarsest_iff :
    ¬ HasCoarsest v streams ↔
    ∃ W ∈ streams, ∃ s : Finset (Pair (CanMerge v streams) Z),
      s.card ≤ (points W.limit).card ∧ ∀ P, IsLogicalInductorStream W v Set.univ P →
        ∃ p ∈ s, ∃ ε : ℚ, 0 < ε ∧ ∃ N, ∀ n ≥ N,
          ε < |P n (p.left,p.query) - P n (p.right,p.query)| := by
  rw [coarsest_iff]
  refine ⟨persistent_gap _ _ _,?_⟩
  rintro ⟨W,hW,_,_,miss⟩ ok
  obtain ⟨P,safe,read⟩ := ok W hW
  obtain ⟨p,_,ε,pos,N,h⟩ := miss P safe
  have eq : P N (p.left,p.query) = P N (p.right,p.query) :=
    read N p.query (Quot.sound p.linked)
  exact (h N le_rfl).not_ge (by rw [eq,sub_self,abs_zero]; exact pos.le)

private theorem coarsen_finset (joint : JointlyCoarsenable v streams)
    (s : Finset (Pair (CanMerge v streams) Z)) :
    ∃ (M : Type) (store : X → M), SupportsOn store v streams ∧
      ∀ p ∈ s, store p.left = store p.right := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨X,id,(supports_iff _ _ _).mpr ?_,by simp⟩
    intro W _
    exact ⟨fun _ => 1,fun _ _ => zero_lt_one,
      fun z _ _ e => congrArg (fun x => aggregate v W.limit (fun _ => 1) (x,z)) e⟩
  | @insert p s _ ih =>
    obtain ⟨A,a,ha,e⟩ := p.linked
    obtain ⟨B,b,hb,rest⟩ := ih
    obtain ⟨C,c,hc,fa,fb⟩ := joint A B a b ha hb
    refine ⟨C,c,hc,fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact fa e
    · exact fb (rest q hq)

/-- Testing pairs of *whole records* suffices, even though testing
pairs of inputs independently would miss conflicting identifications. -/
theorem coarsest_iff_pairwise :
    HasCoarsest v streams ↔ JointlyCoarsenable v streams := by
  constructor
  · rintro ⟨M,store,ok,least⟩ A B a b ha hb
    exact ⟨M,store,ok,least A a ha,least B b hb⟩
  intro joint
  by_contra no
  obtain ⟨W,hW,s,_,miss⟩ := (no_coarsest_iff _ _).mp no
  obtain ⟨M,store,ok,merged⟩ := coarsen_finset v streams joint s
  obtain ⟨P,safe,read⟩ := ok W hW
  obtain ⟨p,hp,ε,pos,N,h⟩ := miss P safe
  have eq : P N (p.left,p.query) = P N (p.right,p.query) := read N p.query (merged p hp)
  exact (h N le_rfl).not_ge (by rw [eq,sub_self,abs_zero]; exact pos.le)

end Rati.Bridge.RestrictedContext
