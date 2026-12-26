/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.EditFactors
import Mathlib.Data.Fintype.Fin

/-!
# Edit factors as dynamical systems

A state sufficient for all continuations gives autonomous dynamics on the
recovered factors. A finite state bound on just one implementation suffices
to compare equality patterns of two such machines.
-/

@[expose] public section

namespace Rati.Physics.EditFactors

variable {I X Y E O : Type}

/-- The kernel of a state description is a right congruence. -/
def Stable (run : List I → X) : Prop :=
  ∀ u v, run u = run v → ∀ q, run (u ++ q) = run (v ++ q)

theorem stable_fold (step : X → I → X) (start : X) :
    Stable (fun w => w.foldl step start) := by
  intro u v h q
  simp only [List.foldl_append, h]

/-- Retain the predictions for all future edits in every context. -/
def future (P : Experiment (List I) E O) (w q : List I) : E → O := P.run (w ++ q)

theorem stable_future (P : Experiment (List I) E O) : Stable (future P) := by
  intro u v h q
  funext r
  simpa only [future, List.append_assoc] using congrFun h (q ++ r)

/-- Every stable description that predicts the current readout determines
the full future response. -/
theorem determines_future {run : List I → X} (h : Stable run) (P : Experiment (List I) E O)
    (predict : Function.FactorsThrough P.run run) :
    Function.FactorsThrough (future P) run :=
  fun u v eq => funext fun q => predict (h u v eq q)

variable {run : List I → X} {other : List I → Y}

/-- Every local state can be updated using its own information alone. -/
theorem Stable.replay (h : Stable run) (A : Set I) :
    Stable (fun w => run (keep A w)) := by
  intro u v eq q
  simp only [keep_append]
  exact h _ _ eq _

/-- A split is a product of autonomous update systems, each ignoring
all edits outside its own alphabet. The coordinates may have arbitrary types. -/
def ProductModel (run : List I → X) (A : Set I) : Prop :=
  ∃ (L R : Type) (l : List I → L) (r : List I → R),
    Stable l ∧ Stable r ∧
    (∀ w i, i ∉ A → l (w ++ [i]) = l w) ∧
    (∀ w i, i ∈ A → r (w ++ [i]) = r w) ∧
    ∀ u v, run u = run v ↔ l u = l v ∧ r u = r v

private theorem ignores {A : Set I} (h : Stable run)
    (skip : ∀ w i, i ∉ A → run (w ++ [i]) = run w) (w : List I) :
    run (keep A w) = run w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    rw [keep_append]
    by_cases hi : i ∈ A
    · rw [keep_one hi]
      exact h _ _ ih _
    · rw [drop_one hi, List.append_nil, skip w i hi, ih]

/-- A representation theorem for arbitrary descriptions, including unstable ones. -/
theorem productModel_iff (run : List I → X) (A : Set I) :
    ProductModel run A ↔ Stable run ∧ Cut run A := by
  constructor
  · rintro ⟨L, R, l, r, hl, hr, sl, sr, joint⟩
    have left (w) := ignores hl sl w
    have right (w) := ignores (A := Aᶜ) hr (fun x i hi => sr x i (by simpa using hi)) w
    have l0 (w) : l (keep Aᶜ w) = l [] := by
      rw [← left (keep Aᶜ w), keep_keep, Set.inter_compl_self, keep_empty]
    have r0 (w) : r (keep A w) = r [] := by
      rw [← right (keep A w), keep_keep, Set.compl_inter_self, keep_empty]
    constructor
    · intro u v eq q
      obtain ⟨leq, req⟩ := (joint u v).mp eq
      exact (joint _ _).mpr ⟨hl _ _ leq q, hr _ _ req q⟩
    · intro u v
      simp only [joint, left, right, l0, r0, and_true, true_and]
  · rintro ⟨h, cut⟩
    refine ⟨X, X, _, _, h.replay A, h.replay Aᶜ, ?_, ?_, cut⟩
    · intro w i hi
      rw [keep_append, drop_one hi, List.append_nil]
    · intro w i hi
      rw [keep_append, drop_one (A := Aᶜ) (by simpa using hi), List.append_nil]

/-- A shortest word reaching a result has no repeated prefix state. -/
theorem Stable.short_word [Fintype X] (h : Stable run) (w : List I) :
    ∃ v, v.length < Fintype.card X ∧ run v = run w := by
  classical
  have found : ∃ n, ∃ v : List I, v.length = n ∧ run v = run w := ⟨_, w, rfl, rfl⟩
  let k := Nat.find found
  obtain ⟨v, len, hit⟩ := Nat.find_spec found
  change v.length = k at len
  let visit (i : Fin (k + 1)) := run (v.take i.val)
  have distinct (i j : Fin (k + 1)) (lt : i < j) : visit i ≠ visit j := by
    intro eq
    have shorter : (v.take i.val ++ v.drop j.val).length < k := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    apply Nat.find_min found shorter
    refine ⟨_, rfl, Eq.trans ?_ hit⟩
    simpa only [List.take_append_drop] using h _ _ eq (v.drop j.val)
  have inj : Function.Injective visit := fun i j eq =>
    le_antisymm (le_of_not_gt fun lt => distinct j i lt eq.symm)
      (le_of_not_gt fun lt => distinct i j lt eq)
  have bound := Fintype.card_le_of_injective visit inj
  rw [Fintype.card_fin] at bound
  exact ⟨v, by omega, hit⟩

/-- To compare two stable kernels, a state bound on one side suffices.
Reduce each prefix to a short representative before taking the next step. -/
theorem kernel_iff_bounded [Fintype X] (h : Stable run) (g : Stable other) :
    (∀ u v, run u = run v ↔ other u = other v) ↔
      ∀ u v, u.length ≤ Fintype.card X → v.length ≤ Fintype.card X →
        (run u = run v ↔ other u = other v) := by
  refine ⟨fun eq u v _ _ => eq u v, fun test => ?_⟩
  have rep (w : List I) : ∃ v : List I, v.length < Fintype.card X ∧
      run v = run w ∧ other v = other w := by
    induction w using List.reverseRecOn with
    | nil =>
      obtain ⟨v, hv, _⟩ := h.short_word []
      exact ⟨[], by simp; omega, rfl, rfl⟩
    | append_singleton w i ih =>
      obtain ⟨u, hu, eq, eq'⟩ := ih
      obtain ⟨v, hv, same⟩ := h.short_word (u ++ [i])
      have step := (test v (u ++ [i]) hv.le (by simp; omega)).mp same
      exact ⟨v, hv, same.trans (h _ _ eq _), step.trans (g _ _ eq' _)⟩
  intro x y
  obtain ⟨u, hu, e, f⟩ := rep x
  obtain ⟨v, hv, e', f'⟩ := rep y
  rw [← e, ← e', ← f, ← f']
  exact test u v hu.le hv.le

/-- No search over words longer than the number of states is needed.
For a finite edit alphabet this is a finite test. -/
theorem cut_iff_bounded [Fintype X] (h : Stable run) (A : Set I) :
    Cut run A ↔ ∀ u v, u.length ≤ Fintype.card X → v.length ≤ Fintype.card X →
      (run u = run v ↔
        run (keep A u) = run (keep A v) ∧ run (keep Aᶜ u) = run (keep Aᶜ v)) := by
  let pair (w) := (run (keep A w), run (keep Aᶜ w))
  have g : Stable pair := by
    intro u v eq q
    exact Prod.ext (h.replay A _ _ (congrArg Prod.fst eq) q)
      (h.replay Aᶜ _ _ (congrArg Prod.snd eq) q)
  simpa only [Cut, pair, Prod.mk.injEq] using kernel_iff_bounded h g

/-- The effect of a word tested at every reachable starting point and by
every subsequent probe. Equality here is a two-sided congruence. -/
def effect (run : List I → X) (w p q : List I) := run (p ++ w ++ q)

private theorem project_effect {A : Set I} (h : Cut run A) (u v : List I) :
    effect run (keep A u) = effect run (keep A v) ↔
      ∀ p q, run (keep A (p ++ u ++ q)) = run (keep A (p ++ v ++ q)) := by
  rw [funext_iff]
  apply forall_congr'
  intro p
  rw [funext_iff]
  apply forall_congr'
  intro q
  unfold effect
  rw [h (p ++ keep A u ++ q)]
  simp [keep_append, keep_keep]

/-- A split seen from a baseline also splits the effects tested everywhere. -/
theorem Cut.effect {A : Set I} (h : Cut run A) : Cut (effect run) A := by
  intro u v
  rw [project_effect h, project_effect h.compl, ← forall_and]
  rw [funext_iff]
  apply forall_congr'
  intro p
  rw [funext_iff, ← forall_and]
  exact forall_congr' fun q => h _ _

/-- Starting from a particular state can introduce new identifications.
The only extra test is whether those identifications survive both deletions. -/
theorem cut_iff_effect (stable : Stable run) (A : Set I) :
    Cut run A ↔ Cut (effect run) A ∧ ∀ u v, run u = run v →
      run (keep A u) = run (keep A v) ∧ run (keep Aᶜ u) = run (keep Aᶜ v) := by
  refine ⟨fun h => ⟨h.effect, fun u v => (h u v).mp⟩, ?_⟩
  rintro ⟨h, descend⟩ u v
  have atStart {x y} (eq : effect run x = effect run y) : run x = run y := by
    simpa [effect] using congrFun (congrFun eq []) []
  have sort (x) : run x = run (keep A x ++ keep Aᶜ x) :=
    atStart ((h _ _).mpr (by simp [keep_keep]))
  refine ⟨descend u v, ?_⟩
  rintro ⟨l, r⟩
  calc
    run u = run (keep A u ++ keep Aᶜ u) := sort u
    _ = run (keep A v ++ keep Aᶜ u) := stable _ _ l _
    _ = run (keep Aᶜ u ++ keep A v) := atStart ((h _ _).mpr (by simp [keep_keep]))
    _ = run (keep Aᶜ v ++ keep A v) := stable _ _ r _
    _ = run v := atStart ((h _ _).mpr (by simp [keep_keep]))

/-- Moving from effects to results at a baseline can merge blocks. -/
theorem component_effect_subset (run : List I → X) (i : I) :
    component (effect run) i ⊆ component run i :=
  fun _ h A ha => h A ha.effect

end Rati.Physics.EditFactors
