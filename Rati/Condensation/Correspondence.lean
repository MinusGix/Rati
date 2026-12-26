/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Perfect

/-!
# Approximate correspondence from singleton and global scores

Both models live on a common support and reconstruct the same observations.
Every merge of two upward families costs at most the full defect of the
second model. No Markov assumption or perfect score is required.
-/

noncomputable section
namespace Rati.Condensation

variable {E S X Y Z : Type} [Fintype E] (μ : Law E)

/-- Residual uncertainty of a target after observing a record. -/
def Law.given (s : E → S) (f : E → X) := μ.H (fun w => (s w, f w)) - μ.H f

theorem Law.given_zero_iff (s : E → S) (f : E → X) :
    μ.given s f = 0 ↔ Function.FactorsThrough s f := by
  have h : Function.FactorsThrough f (fun w => (s w, f w)) :=
    fun _ _ e => congrArg Prod.snd e
  rw [given, sub_eq_zero, eq_comm, μ.H_eq_iff h]
  exact ⟨fun k _ _ he => congrArg Prod.fst (k he), fun k _ _ he => Prod.ext (k he) he⟩

/-- A two-view bound for any shared deterministic subrecord. -/
theorem Law.given_merge (s : E → S) {f : E → X} {g : E → Y} {z : E → Z}
    (left : Function.FactorsThrough z f) (right : Function.FactorsThrough z g) :
    μ.given s z ≤ μ.given s f + μ.given s g +
      (μ.H f + μ.H g - μ.H (fun w => (f w, g w)) - μ.H z) := by
  have h := (μ.submodular_iff (f := fun w => (s w, f w)) (g := fun w => (s w, g w))
    (z := fun w => (s w, z w))
    (fun _ _ he => Prod.ext (congrArg (@Prod.fst S X) he) (left (congrArg Prod.snd he)))
    (fun _ _ he => Prod.ext (congrArg (@Prod.fst S Y) he) (right (congrArg Prod.snd he)))).1
  have le := μ.H_mono (f := fun w => (f w, g w))
    (g := fun w => ((s w, f w), s w, g w))
    (fun _ _ he => Prod.ext (congrArg (fun a => a.1.2) he) (congrArg (fun a => a.2.2) he))
  unfold given
  linarith

/-- Refining an observation can only reduce uncertainty. Equality means
that, given the old observation, the target and the refinement are
independent. The first view includes the old observation explicitly. -/
theorem Law.given_refinement (s : E → S) {f : E → X} {g : E → Y}
    (h : Function.FactorsThrough f g) :
    μ.given s g ≤ μ.given s f ∧
      (μ.given s g = μ.given s f ↔ μ.Independent (fun w => (s w, f w)) g f) := by
  have sm := μ.submodular_iff (f := fun w => (s w, f w)) (g := g) (z := f)
    (fun _ _ he => congrArg Prod.snd he) h
  have same : μ.H (fun w => ((s w, f w), g w)) = μ.H (fun w => (s w, g w)) := by
    apply μ.H_congr
    intro u v
    simp only [Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1.1,e.2⟩, fun e => ⟨⟨e.1,h e.2⟩,e.2⟩⟩
  rw [same] at sm
  unfold given
  rw [← sm.2]
  exact ⟨by linarith only [sm.1],by constructor <;> intro e <;> linarith only [e]⟩

theorem Law.given_le (s : E → S) {f : E → X} {g : E → Y}
    (h : Function.FactorsThrough f g) : μ.given s g ≤ μ.given s f :=
  (μ.given_refinement s h).1

variable {I : Type} [Fintype I] [DecidableEq I]
  {O : I → Type} {L M : Finset I → Type}
  {obs : (i : I) → E → O i} {a : (B : Finset I) → E → L B} {b : (B : Finset I) → E → M B}

/-- Finite Shannon version of (6.14). A leaf supplies an observation block.
The target can be any variable on the same space, including another model's
cone. The root consists of the slots touching all witness blocks. -/
theorem Decodes.tree_bound (d : Decodes obs b) (s : E → S) (t : Tree (Finset I)) :
    μ.given s (block b (t.root touch)) ≤
      t.cost (μ.profile b) touch (fun A => μ.given s (block obs A)) := by
  induction t with
  | leaf A => exact μ.given_le s (d.on_block A)
  | fork l r ihl ihr =>
    have step := μ.given_merge s (block_mono b (Finset.inter_subset_left
      (s₁ := l.root touch) (s₂ := r.root touch))) (block_mono b Finset.inter_subset_right)
    rw [← μ.joint_union] at step
    exact step.trans (add_le_add_left (add_le_add ihl ihr) _)

theorem Tree.root_touch (t : Tree (Finset I)) (C : Finset I) :
    C ∈ t.root touch ↔ ∀ B ∈ t.leaves, ∃ i ∈ B, i ∈ C := by
  induction t with
  | leaf b => simp [Tree.root, Tree.leaves]
  | fork l r ihl ihr =>
    change C ∈ l.root touch ∩ r.root touch ↔ _
    simp only [Finset.mem_inter, ihl, ihr, Tree.leaves, Set.mem_union]
    exact ⟨fun ⟨hl, hr⟩ B h => h.elim (hl B) (hr B),
      fun h => ⟨fun B hb => h B (.inl hb), fun B hb => h B (.inr hb)⟩⟩

theorem Decodes.gap_le (d : Decodes obs b) {F G : Family I} (h : Upper F) (k : Upper G) :
    (μ.profile b).gap F G ≤ μ.score b Finset.univ - μ.joint obs Finset.univ :=
  ((μ.profile b).gap_le_global (μ.joint_empty b) h k).trans
    (sub_le_sub le_rfl (μ.H_mono (d.on_block Finset.univ)))

/-- Accumulate errors for an arbitrary target using one witness per reader. -/
theorem Decodes.collect (d : Decodes obs b) (s : E → S) {A : Finset I} (ha : A.Nonempty) :
    μ.given s (block b (cone A)) ≤ (∑ i ∈ A, μ.given s (obs i)) +
      ((A.card : ℝ) - 1) * (μ.score b Finset.univ - μ.joint obs Finset.univ) := by
  induction A using Finset.induction_on with
  | empty => exact (ha.ne_empty rfl).elim
  | @insert i A hi ih =>
    have leaf := μ.given_le s (d i)
    by_cases hn : A.Nonempty
    · have step := μ.given_merge s (block_mono b (Finset.inter_subset_left (s₁ := cone {i})
        (s₂ := cone A))) (block_mono b Finset.inter_subset_right)
      rw [← μ.joint_union] at step
      have cap := d.gap_le μ (upper_cone (Finset.singleton_nonempty i)) (upper_cone hn)
      change μ.H (block b (cone {i})) + μ.H (block b (cone A)) -
        μ.joint b (cone {i} ∪ cone A) - μ.H (block b (cone {i} ∩ cone A)) ≤ _ at cap
      rw [cone_insert, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one]
      linarith [ih hn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using leaf

/-- A directional bound on the exact cone, with no enlargement of the
target family. Reverse it by exchanging the roles of the two models. -/
theorem score_correspondence (da : Decodes obs a) (db : Decodes obs b)
    {A : Finset I} (ha : A.Nonempty) :
    μ.given (block a (cone A)) (block b (cone A)) ≤
      (∑ i ∈ A, (μ.score a {i} - μ.H (obs i))) +
      ((A.card : ℝ) - 1) * (μ.score b Finset.univ - μ.joint obs Finset.univ) := by
  apply (db.collect μ (block a (cone A)) ha).trans
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro i hi
  have sub : cone A ⊆ cone {i} :=
    fun B hb => mem_cone.mpr (Finset.singleton_subset_iff.mpr (mem_cone.mp hb hi))
  have le := μ.H_mono (f := fun w => (block a (cone A) w, obs i w))
    (g := block a (cone {i})) (fun _ _ he => Prod.ext (block_mono a sub he) (da i he))
  have lower := μ.score_lower a {i}
  rw [touch_one] at lower
  exact sub_le_sub (le.trans lower) le_rfl

end Rati.Condensation
