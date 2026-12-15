/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Experiment
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Decision memory with later observations

The encoder sees a context before the query is known. The decoder receives
the message, the query, and a local observation. There may be several
acceptable answers. Only the size of the message alphabet is charged.
-/

@[expose] public section

namespace Rati.Physics

structure DecisionTask (Q E O A : Type) where
  see : Experiment Q E O
  accepts : Q → E → A → Prop

namespace DecisionTask

variable {Q E O A M N : Type} (T : DecisionTask Q E O A)

/-- One decoder must serve every context and every query. -/
def Works (store : E → M) : Prop :=
  ∃ read : M → Q → O → A, ∀ q e, T.accepts q e (read (store e) q (T.see.run q e))

def FitsIn (n : ℕ) : Prop := ∃ store : E → Fin n, T.Works store

/-- One indistinguishable group defeats every answer. Repetitions are allowed,
so the witness uses at most as many contexts as there are possible answers. -/
def Obstruction (store : E → M) : Prop :=
  ∃ m q o, ∃ against : A → E, ∀ a, store (against a) = m ∧
    T.see.run q (against a) = o ∧ ¬ T.accepts q (against a) a

theorem works_iff_cells (store : E → M) :
    T.Works store ↔ ∀ m q o, ∃ a, ∀ e, store e = m → T.see.run q e = o → T.accepts q e a := by
  constructor
  · rintro ⟨read, h⟩ m q o
    refine ⟨read m q o, ?_⟩
    rintro e rfl rfl
    exact h q e
  · intro h
    refine ⟨fun m q o => Classical.choose (h m q o), fun q e => ?_⟩
    exact Classical.choose_spec (h _ _ _) e rfl rfl

theorem works_iff_no_obstruction (store : E → M) :
    T.Works store ↔ ¬ T.Obstruction store := by
  rw [works_iff_cells]
  constructor
  · rintro h ⟨m, q, o, against, bad⟩
    obtain ⟨a, ok⟩ := h m q o
    exact (bad a).2.2 (ok _ (bad a).1 (bad a).2.1)
  · intro h m q o
    by_contra! bad
    apply h
    refine ⟨m, q, o, fun a => Classical.choose (bad a), ?_⟩
    exact fun a => Classical.choose_spec (bad a)

/-- A pair can share a message in isolation if every query that leaves
them observationally identical admits a common answer. -/
def Compatible (x y : E) : Prop :=
  ∀ q, T.see.run q x = T.see.run q y → ∃ a, T.accepts q x a ∧ T.accepts q y a

theorem compatible_symm {x y : E} (h : T.Compatible x y) : T.Compatible y x := by
  intro q he
  obtain ⟨a, hx, hy⟩ := h q he.symm
  exact ⟨a, hy, hx⟩

theorem compatible_of_equal {store : E → M} (h : T.Works store)
    {x y : E} (he : store x = store y) : T.Compatible x y := by
  obtain ⟨read, ok⟩ := h
  intro q hs
  exact ⟨_, ok q x, by rw [he, hs]; exact ok q y⟩

/-- Every compatible pair can be merged if all other contexts get distinct
messages. Feasibility excludes contexts with no acceptable answer at all. -/
theorem merge_pair (feasible : ∀ q e, ∃ a, T.accepts q e a)
    {x y : E} (h : T.Compatible x y) :
    ∃ store : E → E, T.Works store ∧ store x = store y := by
  classical
  let store : E → E := fun e => if e = y then x else e
  refine ⟨store, (T.works_iff_cells store).mpr ?_, by simp [store]⟩
  intro m q o
  by_cases hm : m = x
  · subst m
    obtain ⟨a, ha⟩ : ∃ a, (T.see.run q x = o → T.accepts q x a) ∧
        (T.see.run q y = o → T.accepts q y a) := by
      by_cases hx : T.see.run q x = o
      · by_cases hy : T.see.run q y = o
        · obtain ⟨a, ax, ay⟩ := h q (hx.trans hy.symm)
          exact ⟨a, fun _ => ax, fun _ => ay⟩
        · obtain ⟨a, ax⟩ := feasible q x
          exact ⟨a, fun _ => ax, fun hy' => (hy hy').elim⟩
      · obtain ⟨a, ay⟩ := feasible q y
        exact ⟨a, fun hx' => (hx hx').elim, fun _ => ay⟩
    refine ⟨a, fun e he ho => ?_⟩
    unfold store at he
    split at he
    · subst e; exact ha.2 ho
    · subst e; exact ha.1 ho
  · obtain ⟨a, ha⟩ := feasible q m
    refine ⟨a, fun e he _ => ?_⟩
    unfold store at he
    split at he
    · exact (hm he.symm).elim
    · exact he.symm ▸ ha

/-- A coarsest representation identifies every pair identified by any
working representation. A smallest alphabet alone need not do this. -/
def Coarsest (store : E → M) : Prop :=
  T.Works store ∧ ∀ {B : Type} (f : E → B), T.Works f →
    ∀ x y, f x = f y → store x = store y

theorem coarsest_iff (feasible : ∀ q e, ∃ a, T.accepts q e a) (store : E → M) :
    T.Coarsest store ↔ T.Works store ∧ ∀ x y, store x = store y ↔ T.Compatible x y := by
  constructor
  · rintro ⟨hw, hc⟩
    refine ⟨hw, fun x y => ⟨T.compatible_of_equal hw, fun h => ?_⟩⟩
    obtain ⟨f, hf, he⟩ := T.merge_pair feasible h
    exact hc f hf x y he
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun f hf x y he => (h x y).mpr (T.compatible_of_equal hf he)⟩

/-- Restricting the possible queries never costs more memory. -/
def restrict {J : Type} (ask : J → Q) : DecisionTask J E O A :=
  ⟨T.see.restrict ask, fun j => T.accepts (ask j)⟩

theorem works_restrict {store : E → M} (h : T.Works store) {J : Type} (ask : J → Q) :
    (T.restrict ask).Works store := by
  obtain ⟨read, ok⟩ := h
  exact ⟨fun m j => read m (ask j), fun j => ok (ask j)⟩

theorem works_more_info {store : E → M} (h : T.Works store)
    (fine : Experiment Q E N) (forget : Q → N → O)
    (hf : ∀ q e, forget q (fine.run q e) = T.see.run q e) :
    ({ T with see := fine } : DecisionTask Q E N A).Works store := by
  obtain ⟨read, ok⟩ := h
  refine ⟨fun m q o => read m q (forget q o), fun q e => ?_⟩
  change T.accepts q e (read (store e) q (forget q (fine.run q e)))
  rw [hf]
  exact ok q e

/-! ## Queries with one right answer -/

variable (see : Experiment Q E O) (want : Experiment Q E A)

def predict : DecisionTask Q E O A := ⟨see, fun q e a => a = want.run q e⟩

theorem predict_compatible (x y : E) :
    (predict see want).Compatible x y ↔
      ∀ q, see.run q x = see.run q y → want.run q x = want.run q y := by
  simp [Compatible, predict]

/-- Two contexts conflict when the same question and observation demand
different answers. -/
def conflicts : SimpleGraph E where
  Adj x y := ∃ q, see.run q x = see.run q y ∧ want.run q x ≠ want.run q y
  symm := ⟨by
    rintro x y ⟨q, hs, hw⟩
    exact ⟨q, hs.symm, Ne.symm hw⟩⟩
  loopless := ⟨by rintro x ⟨_, _, hw⟩; exact hw rfl⟩

theorem predict_works [Nonempty A] (store : E → M) :
    (predict see want).Works store ↔
      ∀ ⦃x y⦄, (conflicts see want).Adj x y → store x ≠ store y := by
  constructor
  · rintro h x y ⟨q, hs, hw⟩ he
    exact hw ((predict_compatible see want x y).mp
      ((predict see want).compatible_of_equal h he) q hs)
  · intro h
    apply ((predict see want).works_iff_cells store).mpr
    intro m q o
    by_cases existsRow : ∃ e, store e = m ∧ see.run q e = o
    · obtain ⟨x, hx, ho⟩ := existsRow
      refine ⟨want.run q x, fun y hy hy' => ?_⟩
      exact by_contra fun hn => h (x := x) (y := y)
        ⟨q, ho.trans hy'.symm, hn⟩ (hx.trans hy.symm)
    · exact ⟨Classical.arbitrary A, fun e he ho => (existsRow ⟨e, he, ho⟩).elim⟩

theorem fits_iff_colorable [Nonempty A] (n : ℕ) :
    (predict see want).FitsIn n ↔ (conflicts see want).Colorable n := by
  constructor
  · rintro ⟨store, h⟩
    exact ⟨SimpleGraph.Coloring.mk store (fun he => (predict_works see want store).mp h he)⟩
  · rintro ⟨c⟩
    exact ⟨c, (predict_works see want c).mpr (fun _ _ he => c.valid he)⟩

/-- The original experiment criterion is recovered when no later signal
is available. -/
theorem blind_iff [Nonempty A] (store : E → M) :
    (predict (⟨fun _ _ => ()⟩ : Experiment Q E Unit) want).Works store ↔
      want.Sufficient store := by
  rw [Experiment.sufficient_iff_decoder]
  constructor
  · rintro ⟨read, h⟩
    exact ⟨fun m q => read m q (), h⟩
  · rintro ⟨read, h⟩
    exact ⟨fun m q _ => read m q, h⟩

/-- A canonical coarsest partition exists exactly when the relation
"can share a message" is transitive. -/
theorem coarsest_predict_iff [Nonempty A] :
    (∃ (B : Type) (store : E → B), (predict see want).Coarsest store) ↔
      ∀ {x y z}, (predict see want).Compatible x y → (predict see want).Compatible y z →
        (predict see want).Compatible x z := by
  let D := predict see want
  have feasible : ∀ q e, ∃ a, D.accepts q e a := fun q e => ⟨want.run q e, rfl⟩
  constructor
  · rintro ⟨_, store, h⟩
    have eq := ((D.coarsest_iff feasible store).mp h).2
    intro x y z hxy hyz
    exact (eq x z).mp (((eq x y).mpr hxy).trans ((eq y z).mpr hyz))
  · intro trans
    have eq (x y : E) : D.Compatible x = D.Compatible y ↔ D.Compatible x y := by
      constructor
      · intro he
        rw [he]
        exact (predict_compatible see want y y).mpr (fun _ _ => rfl)
      · intro h
        exact funext fun z => propext ⟨trans (D.compatible_symm h), trans h⟩
    refine ⟨E → Prop, D.Compatible, (D.coarsest_iff feasible _).mpr ⟨?_, eq⟩⟩
    apply (predict_works see want _).mpr
    rintro x y ⟨q, hs, hn⟩ he
    exact hn ((predict_compatible see want x y).mp ((eq x y).mp he) q hs)

/-! ## Every simple graph arises with a single observation bit -/

/-- A query names an ordered pair of adjacent contexts. The observation
says whether the context is an endpoint. The answer identifies the first. -/
abbrev EdgeQuery (G : SimpleGraph E) := {xy : E × E // G.Adj xy.1 xy.2}

variable [DecidableEq E] (G : SimpleGraph E)

def endpoint : Experiment (EdgeQuery G) E Bool :=
  ⟨fun q e => decide (e = q.val.1 ∨ e = q.val.2)⟩

def firstEndpoint : Experiment (EdgeQuery G) E Bool :=
  ⟨fun q e => decide (e = q.val.1)⟩

theorem realize_graph : conflicts (endpoint G) (firstEndpoint G) = G := by
  ext x y
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, hs, hn⟩
    change G.Adj a b at hab
    simp only [endpoint, firstEndpoint, decide_eq_decide] at hs hn
    by_cases hx : x = a
    · subst x
      have hy := (hs.mp (.inl rfl)).resolve_left (fun h => hn (by simp [h]))
      exact hy.symm ▸ hab
    · have hy : y = a := by_contra fun h => hn (by simp [hx, h])
      have hb := (hs.mpr (.inl hy)).resolve_left hx
      rw [hb, hy]
      exact hab.symm
  · intro h
    refine ⟨⟨(x, y), h⟩, ?_, ?_⟩ <;> simp [endpoint, firstEndpoint, h.ne.symm]

end DecisionTask
end Rati.Physics
