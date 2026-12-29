/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.CommonPart
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Range

/-!
# Learning compositional concepts by refining context probes

An action can be a one-hole constructor with its other arguments fixed. A probe
is a list of such actions in execution order. The learner can observe outputs
on a family of examples and on their one-action extensions. The examples must
cover every possible future behavior, but may be redundant and unlabeled.

The finite check below compares successor rows whenever the current rows agree.
Each failure supplies one new probe that strictly increases the number of rows.
With n distinct behaviors, at most n probes (counting the empty probe) suffice.
When the action alphabet is finite, all checks and table entries are finite.
No equality test on functions of arbitrary futures is needed by the learner.
-/

@[expose] public section

namespace Rati.Condensation.ContextLearning

variable {X A Y I : Type} (step : X → A → X) (out : X → Y) (rep : I → X)

/-- Ground truth on arbitrary future contexts. -/
def future (x : X) (z : List A) : Y := out (z.foldl step x)

/-- Only this finite restriction of the behavior is recorded. -/
def row (E : Finset (List A)) (x : X) : E → Y := fun z => future step out x z

/-- A semantic assumption on the examples, stronger than covering current rows. -/
def Covers : Prop := ∀ x, ∃ i, future step out x = future step out (rep i)

/-- Testable from queries on examples and their immediate extensions. -/
def Stable (E : Finset (List A)) : Prop :=
  ∀ i j, row step out E (rep i) = row step out E (rep j) →
    ∀ a, row step out E (step (rep i) a) = row step out E (step (rep j) a)

private theorem shift {x y : X} (h : future step out x = future step out y) (a : A) :
    future step out (step x a) = future step out (step y a) :=
  funext fun z => congrFun h (a :: z)

private theorem restrict_row {x y : X} (E : Finset (List A))
    (h : future step out x = future step out y) :
    row step out E x = row step out E y :=
  funext fun z => congrFun h z.val

/-- Agreement propagates to arbitrary expressions, even outside the training set. -/
theorem propagate (cover : Covers step out rep) {E : Finset (List A)}
    (ok : Stable step out rep E) {x y : X} (h : row step out E x = row step out E y)
    (a : A) : row step out E (step x a) = row step out E (step y a) := by
  obtain ⟨i, hi⟩ := cover x
  obtain ⟨j, hj⟩ := cover y
  rw [restrict_row step out E (shift step out hi a), restrict_row step out E (shift step out hj a)]
  exact ok i j ((restrict_row step out E hi).symm.trans (h.trans (restrict_row step out E hj))) a

/-- A binary constructor descends to the learned concepts if the action set
includes both one-hole contexts. No commutativity or associativity is needed. -/
theorem binary_congr (cover : Covers step out rep) {E : Finset (List A)}
    (ok : Stable step out rep E) (op : X → X → X)
    (left : ∀ y, ∃ a, ∀ x, step x a = op x y)
    (right : ∀ x, ∃ a, ∀ y, step y a = op x y)
    {x x' y y' : X} (hx : row step out E x = row step out E x')
    (hy : row step out E y = row step out E y') :
    row step out E (op x y) = row step out E (op x' y') := by
  obtain ⟨a, ha⟩ := left y
  obtain ⟨b, hb⟩ := right x'
  have first := propagate step out rep cover ok hx a
  have second := propagate step out rep cover ok hy b
  rw [ha, ha] at first
  rw [hb, hb] at second
  exact first.trans second

/-- Necessary and sufficient stopping criterion for exact prediction. The
opposite factorization always holds, so this record is also coarsest. -/
theorem stable_iff (cover : Covers step out rep) {E : Finset (List A)} (base : [] ∈ E) :
    Stable step out rep E ↔ Function.FactorsThrough (future step out) (row step out E) := by
  constructor
  · intro ok x y h
    funext z
    induction z generalizing x y with
    | nil => exact congrFun h ⟨[], base⟩
    | cons a z ih => exact ih (propagate step out rep cover ok h a)
  · exact fun exactRows _ _ h a => restrict_row step out E (shift step out (exactRows h) a)

/-- Look up a representative matching the current row, then use its sampled
successor row. Only these two training tables are parameters of the update.
The choice of a matching representative is immaterial at stability. -/
noncomputable def update [Nonempty I] {R : Type} (table : I → R) (next : I → A → R)
    (current : R) (a : A) : R :=
  next (Function.invFun table current) a

/-- After receiving a single initial row, no further probes of the test
expression are required. Read the empty column after rolling out the table. -/
theorem predict [Nonempty I] (cover : Covers step out rep) {E : Finset (List A)}
    (base : [] ∈ E) (ok : Stable step out rep E) (x : X) (z : List A) :
    let table := row step out E ∘ rep
    let next := fun i a => row step out E (step (rep i) a)
    (z.foldl (update table next) (row step out E x)) ⟨[], base⟩ = future step out x z := by
  induction z generalizing x with
  | nil => rfl
  | cons a z ih =>
    obtain ⟨i, same⟩ := cover x
    have matchRow : (row step out E ∘ rep)
        (Function.invFun (row step out E ∘ rep) (row step out E x)) = row step out E x :=
      Function.invFun_eq ⟨i, (restrict_row step out E same).symm⟩
    dsimp only [List.foldl, update]
    rw [propagate step out rep cover ok matchRow a]
    exact ih (step x a)

/-- The learned record is common information exactly when each reader can
answer all future queries. Readers may use entirely different observations. -/
theorem common_iff (cover : Covers step out rep) {E : Finset (List A)} (base : [] ∈ E)
    (ok : Stable step out rep E) {J : Type} {O : J → Type} (obs : (j : J) → X → O j)
    (readers : Finset J) :
    Function.FactorsThrough (row step out E) (part obs readers) ↔
      ∀ j ∈ readers, Function.FactorsThrough (future step out) (obs j) := by
  rw [universal]
  exact ⟨fun h j hj _ _ e => (stable_iff step out rep cover base).mp ok (h j hj e),
    fun h j hj _ _ e => restrict_row step out E (h j hj e)⟩

section Refinement

variable [Fintype I]

/-- Number of distinct observed signatures, ignoring repeated representatives. -/
noncomputable def width (E : Finset (List A)) : ℕ := by
  classical
  exact Fintype.card (Set.range (row step out E ∘ rep))

theorem width_le (E : Finset (List A)) : width step out rep E ≤ Fintype.card I := by
  classical
  exact Fintype.card_range_le _

/-- Every distinct row needs its own state in any exact representation. -/
theorem width_le_memory (E : Finset (List A)) {M : Type} [Fintype M] (store : X → M)
    (h : Function.FactorsThrough (future step out) store) :
    width step out rep E ≤ Fintype.card M := by
  classical
  let sig := row step out E ∘ rep
  apply Fintype.card_le_of_injective (fun r : Set.range sig => store (rep r.property.choose))
  intro r s same
  apply Subtype.ext
  exact r.property.choose_spec.symm.trans
    ((restrict_row step out E (h same)).trans s.property.choose_spec)

/-- A failed check provides a longer probe. It splits at least one old class
and preserves all previous distinctions. No coverage assumption is used. -/
theorem refine_probe [DecidableEq A] (E : Finset (List A)) (bad : ¬ Stable step out rep E) :
    ∃ a z, z ∈ E ∧ a :: z ∉ E ∧
      width step out rep E < width step out rep (insert (a :: z) E) := by
  classical
  unfold Stable at bad
  push Not at bad
  obtain ⟨i, j, same, a, ne⟩ := bad
  obtain ⟨z, diff⟩ := Function.ne_iff.mp ne
  have split : future step out (rep i) (a :: z.val) ≠ future step out (rep j) (a :: z.val) := diff
  refine ⟨a, z.val, z.property, fun h => split (congrFun same ⟨_, h⟩), ?_⟩
  let F := insert (a :: z.val) E
  let old := row step out E ∘ rep
  let new := row step out F ∘ rep
  let forget : Set.range new → Set.range old := fun r =>
    ⟨fun q => r.val ⟨q.val, Finset.mem_insert_of_mem q.property⟩, by
      obtain ⟨k, hk⟩ := r.property
      exact ⟨k, by rw [← hk]; rfl⟩⟩
  apply Fintype.card_lt_of_surjective_not_injective forget
  · rintro ⟨_, k, rfl⟩
    exact ⟨⟨new k, k, rfl⟩, rfl⟩
  · intro inj
    have he : new i = new j :=
      congrArg Subtype.val (inj (a₁ := ⟨new i, i, rfl⟩) (a₂ := ⟨new j, j, rfl⟩) (Subtype.ext same))
    exact split (congrFun he ⟨_, Finset.mem_insert_self ..⟩)

/-- Starting at any stage, each additional probe earns at least one new
distinction. This also bounds refinement when examples are redundant. -/
theorem finish (E : Finset (List A)) :
    ∃ F, E ⊆ F ∧ Stable step out rep F ∧
      F.card + width step out rep E ≤ E.card + width step out rep F ∧
      ((∀ z ∈ E, z.length < E.card) → ∀ z ∈ F, z.length < F.card) := by
  classical
  by_cases ok : Stable step out rep E
  · exact ⟨E, Finset.Subset.refl _, ok, le_rfl, id⟩
  obtain ⟨a, z, hz, fresh, more⟩ := refine_probe step out rep E ok
  obtain ⟨F, sub, stable, size, depth⟩ := finish (insert (a :: z) E)
  have card := Finset.card_insert_of_notMem fresh
  refine ⟨F, (Finset.subset_insert ..).trans sub, stable, by omega, ?_⟩
  intro h
  apply depth
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · rw [List.length_cons, card]
    exact Nat.succ_lt_succ (h z hz)
  · rw [card]
    exact Nat.lt_succ_of_lt (h w hw)
termination_by Fintype.card I - width step out rep E
decreasing_by
  classical
  have := width_le step out rep (insert (a :: z) E)
  omega

/-- With n distinct behaviors, the learner needs at most n distinct probes of
length strictly below n. The result predicts every finite composition.
Apply `width_le_memory` for a bound in terms of any exact hidden machine. -/
theorem learn [Nonempty I] (cover : Covers step out rep) :
    ∃ E : Finset (List A), [] ∈ E ∧ E.card ≤ width step out rep E ∧
      (∀ z ∈ E, z.length < E.card) ∧ Stable step out rep E ∧
      Function.FactorsThrough (future step out) (row step out E) := by
  classical
  obtain ⟨E, sub, stable, size, depth⟩ := finish step out rep {[]}
  have base : [] ∈ E := sub (Finset.mem_singleton_self _)
  have pos : 0 < width step out rep {[]} := by
    unfold width
    exact Fintype.card_pos_iff.mpr (Set.range_nonempty _).to_subtype
  rw [Finset.card_singleton] at size
  exact ⟨E, base, by omega, depth (by simp), stable, (stable_iff step out rep cover base).mp stable⟩

end Refinement

/-- A closed table which covers all *current* rows can still fail tomorrow.
The missing intermediate expression 1 looks like 0 until one more action. -/
theorem insufficient :
    let advance := fun (x : ℕ) (_ : Unit) => x + 1
    let label := fun x : ℕ => decide (2 ≤ x)
    let examples := fun b : Bool => if b then 2 else 0
    let E : Finset (List Unit) := {[]}
    Stable advance label examples E ∧
    (∀ x, ∃ i, row advance label E x = row advance label E (examples i)) ∧
    ¬ Function.FactorsThrough (future advance label) (row advance label E) := by
  intro advance label examples E
  have eq (x y : ℕ) (h : label x = label y) :
      row advance label E x = row advance label E y := by
    funext z
    obtain ⟨w, hw⟩ := z
    obtain rfl := Finset.mem_singleton.mp hw
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have he : label (examples i) = label (examples j) :=
      congrFun h ⟨[], Finset.mem_singleton_self _⟩
    cases i <;> cases j <;> first | exact fun _ => rfl | contradiction
  · intro x
    cases h : label x
    · exact ⟨false, eq _ _ h⟩
    · exact ⟨true, eq _ _ h⟩
  · intro h
    have bad : false = true := congrFun (h (eq 0 1 rfl)) [()]
    contradiction

end Rati.Condensation.ContextLearning
