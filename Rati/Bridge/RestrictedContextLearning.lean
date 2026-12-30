/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextDynamic

/-!
# Learning concepts for a restricted family of evidence streams

Choose one positive weighting per possible final support. The vector of
weighted outputs supplies a new observation table. We can ask the original
context learner to preserve those observations, including after arbitrary
actions. Optimizing over weightings gives the exact memory requirement.

There is also a test using only the examples. For k available memory states,
guess a label for each representative, then solve linear systems for pairs
with a common label, testing words of length below k. With a finite action
alphabet these are finite systems. A behavioral cover of the original output
vectors is still required.
-/

namespace Rati.Bridge.RestrictedContext

open Rati.Condensation.ContextLearning Rati.LogicalInduction

variable {X A H I M : Type} (step : X → A → X) (out : X → H → ℚ)
  (streams : Set (WorldStream H))

/-- With all evidence streams allowed, the original problem is recovered. -/
theorem unrestricted (store : X → M) :
    SupportsOn store (ContextMarket.payoff step out) Set.univ ↔
      ContextMarket.Supports step out store :=
  ⟨fun ok W => ok W (Set.mem_univ _),fun ok W _ => ok W⟩

/-- The same limit is represented only once even if many streams reach it. -/
abbrev Terminal (streams : Set (WorldStream H)) :=
  {S : Set H // ∃ W ∈ streams, W.limit = S}

/-- Positive rational weights can vary between terminal supports. -/
structure Weights (streams : Set (WorldStream H)) where
  weight : Terminal streams → H → ℚ
  pos : ∀ S w, w ∈ S.val → 0 < weight S w

variable [Finite H]

/-- The new vector label is an unnormalized mean on each support. A common
scale factor on one support has no effect on equality of these labels. -/
noncomputable def score {streams : Set (WorldStream H)} (b : Weights streams)
    (x : X) (S : Terminal streams) : ℚ :=
  ∑ w ∈ points S.val, b.weight S w * out x w

/-- The support test becomes ordinary concept preservation for *some*
choice of weighted outputs. The choice is shared across all future queries. -/
theorem factors_iff (store : X → M) :
    SupportsOn store (ContextMarket.payoff step out) streams ↔
      ∃ b : Weights streams, Function.FactorsThrough (future step (score out b)) store := by
  rw [supports_iff]
  constructor
  · intro ok
    have each (S : Terminal streams) : Joint store (ContextMarket.payoff step out) S.val := by
      obtain ⟨W,hW,eq⟩ := S.property
      rw [← eq]
      exact ok W hW
    unfold Joint at each
    choose μ h using each
    exact ⟨⟨μ,fun S => (h S).1⟩,fun _ _ e => funext fun z => funext fun S => (h S).2 z e⟩
  rintro ⟨b,h⟩ W hW
  let S : Terminal streams := ⟨W.limit,W,hW,rfl⟩
  exact ⟨b.weight S,b.pos S,fun z _ _ e => congrFun (congrFun (h e) z) S⟩

/-- Equivalently, a record must solve the original unrestricted problem
on the transformed family of outputs. -/
theorem score_iff (store : X → M) :
    SupportsOn store (ContextMarket.payoff step out) streams ↔
      ∃ b : Weights streams, ContextMarket.Supports step (score out b) store := by
  simp only [factors_iff, ContextMarket.supports_iff]

variable (rep : I → X)

theorem score_cover (cover : Covers step out rep) (b : Weights streams) :
    Covers step (score out b) rep := by
  intro x
  obtain ⟨i,h⟩ := cover x
  refine ⟨i,funext fun z => funext fun S => Finset.sum_congr rfl fun w _ => ?_⟩
  exact congrArg (fun q => b.weight S w * q) (congrFun (congrFun h z) w)

variable [Fintype I] [Nonempty I] [Fintype M]

/-- Minimum capacity is attained by a stable observation table for a
suitable choice of weights. The number of probes is bounded by
the number of rows. The original context learner updates the table. -/
theorem capacity_iff (cover : Covers step out rep) :
    (∃ store : X → M, SupportsOn store (ContextMarket.payoff step out) streams) ↔
    ∃ (b : Weights streams) (E : Finset (List A)), [] ∈ E ∧
      E.card ≤ width step (score out b) rep E ∧ (∀ z ∈ E, z.length < E.card) ∧
      Stable step (score out b) rep E ∧ width step (score out b) rep E ≤ Fintype.card M := by
  constructor
  · rintro ⟨store,h⟩
    obtain ⟨b,ok⟩ := (factors_iff _ _ _ _).mp h
    obtain ⟨E,base,size,depth,stable,_⟩ :=
      learn step (score out b) rep (score_cover step out streams rep cover b)
    exact ⟨b,E,base,size,depth,stable,width_le_memory step _ rep E store ok⟩
  rintro ⟨b,E,base,_,_,stable,le⟩
  obtain ⟨store,h⟩ := (ContextMarket.capacity_iff step (score out b) rep
    (M := M) (score_cover step out streams rep cover b) E base stable).mpr le
  exact ⟨store,(score_iff _ _ _ _).mpr ⟨b,h⟩⟩


section Short

variable {Y : Type} (label : X → Y)

/-- Stop refinement at a prescribed depth or at stability, whichever
comes first. Each additional probe increases the width. -/
private theorem refine_until (cover : Covers step label rep) (n : ℕ) :
    ∃ E : Finset (List A), [] ∈ E ∧ E.card ≤ n + 1 ∧ E.card ≤ width step label rep E ∧
      (∀ z ∈ E, z.length < E.card) ∧
      (Stable step label rep E ∨ n + 2 ≤ width step label rep E) := by
  classical
  induction n with
  | zero =>
    have pos : 0 < width step label rep {[]} := by
      unfold width
      exact Fintype.card_pos_iff.mpr (Set.range_nonempty _).to_subtype
    refine ⟨{[]},by simp,le_rfl,pos,by simp,?_⟩
    by_cases two : 2 ≤ width step label rep {[]}
    · exact Or.inr two
    -- A one-row table is already stable, since the examples cover successors.
    have one : Fintype.card (Set.range (row step label {[]} ∘ rep)) ≤ 1 :=
      show width step label rep {[]} ≤ 1 by omega
    left
    intro i j _ a
    obtain ⟨k,hk⟩ := cover (step (rep i) a)
    obtain ⟨l,hl⟩ := cover (step (rep j) a)
    have eq : row step label {[]} (rep k) = row step label {[]} (rep l) :=
      congrArg Subtype.val (Fintype.card_le_one_iff.mp one
        ⟨_,k,rfl⟩ ⟨_,l,rfl⟩)
    funext z
    exact (congrFun hk z.val).trans ((congrFun eq z).trans (congrFun hl.symm z.val))
  | succ n ih =>
    obtain ⟨E,base,bound,size,depth,h⟩ := ih
    by_cases stable : Stable step label rep E
    · exact ⟨E,base,by omega,size,depth,Or.inl stable⟩
    have lower := h.resolve_left stable
    obtain ⟨a,z,hz,fresh,more⟩ := refine_probe step label rep E stable
    have card := Finset.card_insert_of_notMem fresh
    refine ⟨insert (a :: z) E,Finset.mem_insert_of_mem base,by omega,by omega,?_,Or.inr (by omega)⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [List.length_cons, card]
      exact Nat.succ_lt_succ (depth z hz)
    · rw [card]
      exact Nat.lt_succ_of_lt (depth w hw)

omit [Nonempty I] in
private theorem width_le_labels (E : Finset (List A)) (f : I → M)
    (ok : Function.FactorsThrough (row step label E ∘ rep) f) :
    width step label rep E ≤ Fintype.card M := by
  classical
  let sig := row step label E ∘ rep
  apply Fintype.card_le_of_injective (fun r : Set.range sig => f r.property.choose)
  intro r s same
  exact Subtype.ext (r.property.choose_spec.symm.trans ((ok same).trans s.property.choose_spec))

/-- If examples with a common label agree on all short futures, then
refinement must stop within the size of the label alphabet. This does
not require a transition function on the proposed labels. -/
theorem short_table (cover : Covers step label rep) (f : I → M)
    (ok : ∀ i j, f i = f j → ∀ z : List A, z.length < Fintype.card I →
      z.length < Fintype.card M →
      future step label (rep i) z = future step label (rep j) z) :
    ∃ E : Finset (List A), [] ∈ E ∧ E.card ≤ width step label rep E ∧
      (∀ z ∈ E, z.length < E.card) ∧ Stable step label rep E ∧
      width step label rep E ≤ Fintype.card M := by
  classical
  obtain ⟨E,base,bound,size,depth,h⟩ :=
    refine_until step rep label cover (min (Fintype.card I - 1) (Fintype.card M - 1))
  have pos := Fintype.card_pos (α := I)
  have : Nonempty M := Nonempty.map f inferInstance
  have posM := Fintype.card_pos (α := M)
  have le : width step label rep E ≤ Fintype.card M := by
    apply width_le_labels step rep label E f
    intro i j same
    refine funext fun z => ok i j same z.val ?_ ?_ <;>
      have := depth z.val z.property <;> omega
  refine ⟨E,base,size,depth,?_,le⟩
  by_contra bad
  have lower := h.resolve_left bad
  have upper := width_le step label rep E
  omega

end Short

/-- The full capacity problem reduces to a common labeling of the
representatives and separate positive linear systems on the terminal
supports. Every tested word is strictly shorter than both the
proposed memory capacity and the number of representatives. -/
theorem labels_iff (cover : Covers step out rep) :
    (∃ store : X → M, SupportsOn store (ContextMarket.payoff step out) streams) ↔
    ∃ (f : I → M) (b : Weights streams), ∀ i j, f i = f j → ∀ z : List A,
      z.length < Fintype.card I → z.length < Fintype.card M →
      future step (score out b) (rep i) z = future step (score out b) (rep j) z := by
  constructor
  · rintro ⟨store,h⟩
    obtain ⟨b,ok⟩ := (factors_iff _ _ _ _).mp h
    exact ⟨store ∘ rep,b,fun _ _ e z _ _ => congrFun (ok e) z⟩
  rintro ⟨f,b,ok⟩
  exact (capacity_iff step out streams rep cover).mpr
    ⟨b,short_table step rep (score out b) (score_cover step out streams rep cover b) f ok⟩

end Rati.Bridge.RestrictedContext
