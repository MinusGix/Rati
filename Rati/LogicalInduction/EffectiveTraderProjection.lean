/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderValue

/-!
# Finite presentations of effective trader tests

A table of exactly the possible values of a finite order makes both
strict tests decidable. The table can be empty if no worlds remain.
Repeated values and repeated claims are harmless.

A finite projection of the evidence onto any list of named claims gives
such a table. For Boolean claims it suffices to decide which simultaneous
finite truth assignments extend to a surviving world. There is no need
to enumerate worlds or compute their entire payoff functions.
-/

namespace Rati.LogicalInduction.Universal.Effective

open scoped Groups.Program
open Groups.Program (le_prim)

variable {Φ World α β γ : Type*}

/-- Exact finite image of each order, uniformly in the date and order. -/
def PayoffTable [Primcodable Φ] (W : WorldStream World) (eval : World → Φ → ℚ) : Prop :=
  ∃ table : ℕ → Order Φ → List ℚ, Computable₂ table ∧
    ∀ n o v, v ∈ table n o ↔ ∃ w ∈ W.atDay n, v = value (eval w) (shares o)

/-- All realizable joint payoff vectors for any finite list of claims. -/
def Projections [Primcodable Φ] (W : WorldStream World) (eval : World → Φ → ℚ) : Prop :=
  ∃ rows : ℕ → List Φ → List (List ℚ), Computable₂ rows ∧
    ∀ n xs ys, ys ∈ rows n xs ↔ ∃ w ∈ W.atDay n, ys = xs.map (eval w)

variable {W : WorldStream World} {eval : World → Φ → ℚ}

private theorem slack (b : ℚ) (vs : List ℚ) (h : ∀ v ∈ vs, b < v) :
    ∃ d > b, ∀ v ∈ vs, d ≤ v := by
  induction vs with
  | nil => exact ⟨b + 1, lt_add_one _, by simp⟩
  | cons v vs ih =>
    obtain ⟨d, gt, low⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨min v d, lt_min (h v List.mem_cons_self) gt, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | mem
    · exact min_le_left ..
    exact (min_le_right ..).trans (low x mem)

private theorem above : PrimrecRel (fun v b : ℚ => b < v) :=
  le_prim.not.of_eq fun _ _ => not_le

/-- A finite cover of the range suffices to turn pointwise strict inequalities
into a single strict floor. The cover may contain unattained values. -/
theorem strictFloor_iff_of_finite {n : ℕ} {o : Order Φ} {b : ℚ}
    (finite : ∃ vs : List ℚ, ∀ w ∈ W.atDay n, value (eval w) (shares o) ∈ vs) :
    StrictFloor W eval n o b ↔ ∀ w ∈ W.atDay n, b < value (eval w) (shares o) := by
  constructor
  · rintro ⟨d, gt, low⟩ w hw
    exact gt.trans_le (low w hw)
  intro gt
  obtain ⟨vs, mem⟩ := finite
  obtain ⟨d, more, low⟩ := slack b (vs.filter fun v => decide (b < v))
    (fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2)
  exact ⟨d, more, fun w hw =>
    low _ (List.mem_filter.mpr ⟨mem w hw, decide_eq_true (gt w hw)⟩)⟩

private theorem test_comp [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β}
    (hp : PrimrecPred p) (hf : Computable f) : ComputablePred (fun a => p (f a)) := by
  classical
  exact (hp.decide.to_comp.comp hf).computablePred

variable [Primcodable Φ]

open Computable in
theorem PayoffTable.floor_computable (tab : PayoffTable W eval) :
    ComputablePred fun x : ℕ × Order Φ × ℚ => StrictFloor W eval x.1 x.2.1 x.2.2 := by
  obtain ⟨table, comp, spec⟩ := tab
  have test : ComputablePred fun x : ℕ × Order Φ × ℚ =>
      ∀ v ∈ table x.1 x.2.1, x.2.2 < v :=
    test_comp above.forall_mem_list ((comp.comp fst (fst.comp snd)).pair (snd.comp snd))
  apply test.of_eq
  rintro ⟨n, o, b⟩
  constructor
  · intro all
    obtain ⟨d, gt, low⟩ := slack b (table n o) all
    exact ⟨d, gt, fun w hw => low _ ((spec n o _).mpr ⟨w, hw, rfl⟩)⟩
  rintro ⟨d, gt, low⟩ v hv
  obtain ⟨w, hw, rfl⟩ := (spec n o v).mp hv
  exact gt.trans_le (low w hw)

open Computable in
theorem PayoffTable.winner_computable (tab : PayoffTable W eval) :
    ComputablePred fun x : ℕ × Order Φ × ℚ =>
      ∃ w ∈ W.atDay x.1, x.2.2 < value (eval w) (shares x.2.1) := by
  obtain ⟨table, comp, spec⟩ := tab
  have test : ComputablePred fun x : ℕ × Order Φ × ℚ =>
      ∃ v ∈ table x.1 x.2.1, x.2.2 < v :=
    test_comp (p := fun p : List ℚ × ℚ => ∃ v ∈ p.1, p.2 < v)
      above.exists_mem_list ((comp.comp fst (fst.comp snd)).pair (snd.comp snd))
  apply test.of_eq
  rintro ⟨n, o, b⟩
  constructor
  · rintro ⟨v, mem, gt⟩
    obtain ⟨w, hw, rfl⟩ := (spec n o v).mp mem
    exact ⟨w, hw, gt⟩
  rintro ⟨w, hw, gt⟩
  exact ⟨_, (spec n o _).mpr ⟨w, hw, rfl⟩, gt⟩

theorem PayoffTable.floors (tab : PayoffTable W eval) : Floors W eval :=
  tab.floor_computable.to_re

theorem PayoffTable.winners (tab : PayoffTable W eval) : Winners W eval :=
  tab.winner_computable.to_re

open Computable in
private theorem collect [Primcodable α] [Primcodable β] [Primcodable γ]
    {xs : α → List β} {f : α → β → List γ} (d : β) (input : Computable xs)
    (emit : Computable₂ f) : Computable (fun a => (xs a).flatMap (f a)) := by
  let step (a : α) (p : ℕ × List γ) := p.2 ++ f a ((xs a).getD p.1 d)
  have op : Computable₂ step :=
    list_append.comp (snd.comp snd)
      (emit.comp fst ((Primrec.list_getD d).to_comp.comp (input.comp fst) (fst.comp snd)))
  refine (nat_rec (list_length.comp input) (const []) op).of_eq ?_
  intro a
  suffices ∀ n ≤ (xs a).length, Nat.rec ([] : List γ) (fun i ys => step a (i, ys)) n =
      ((xs a).take n).flatMap (f a) by simpa using this (xs a).length le_rfl
  intro n le
  induction n with
  | zero => simp
  | succ n ih =>
    have lt : n < (xs a).length := le
    rw [List.take_succ_eq_append_getElem lt, List.flatMap_append]
    simpa [step, List.getD, lt] using ih lt.le

private def quote [DecidableEq Φ] (row : List Φ × List ℚ) (x : Φ) : ℚ :=
  row.2.getD (row.1.idxOf x) 0

private theorem quote_prim [DecidableEq Φ] : Primrec₂ (quote (Φ := Φ)) :=
  (Primrec.list_getD 0).comp (Primrec.snd.comp .fst)
    (Primrec.list_idxOf.comp .snd (Primrec.fst.comp .fst))

omit [Primcodable Φ] in
private theorem quote_value [DecidableEq Φ] (p : Φ → ℚ) (xs : List Φ) (o : Order Φ)
    (covers : ∀ u ∈ o, u.1 ∈ xs) :
    value (quote (xs, xs.map p)) (shares o) = value p (shares o) := by
  induction o with
  | nil => simp
  | cons u o ih =>
    have same : quote (xs, xs.map p) u.1 = p u.1 := by
      simp [quote, List.getD, List.getElem?_idxOf (covers u List.mem_cons_self)]
    rw [shares_cons, value_add, value_add, value_single, value_single, same,
      ih (fun _ h => covers _ (List.mem_cons_of_mem _ h))]

open Computable in
/-- Project to exactly the claims in the order. If a name is repeated, the
first occurrence suffices because every row is realized by one world. -/
theorem Projections.payoffTable (proj : Projections W eval) : PayoffTable W eval := by
  classical
  obtain ⟨rows, comp, spec⟩ := proj
  let names (o : Order Φ) := o.map Prod.fst
  let emit (p : ℕ × Order Φ) (ys : List ℚ) := [value (quote (names p.2, ys)) (shares p.2)]
  have cn : Primrec names := Primrec.list_map .id (Primrec.fst.comp .snd)
  have input : Computable fun p : ℕ × Order Φ => rows p.1 (names p.2) :=
    comp.comp fst (cn.to_comp.comp snd)
  have emit_comp : Computable₂ emit := list_cons.comp
    ((price_computable quote_prim.to_comp).comp
      ((cn.to_comp.comp (snd.comp fst)).pair snd) (snd.comp fst)) (const [])
  refine ⟨fun n o => (rows n (names o)).flatMap (emit (n, o)), collect [] input emit_comp, ?_⟩
  intro n o v
  have eq (p : Φ → ℚ) : value (quote (names o, (names o).map p)) (shares o) =
      value p (shares o) :=
    quote_value p _ _ fun u hu => List.mem_map.mpr ⟨u, hu, rfl⟩
  simp only [List.mem_flatMap, emit, List.mem_singleton]
  constructor
  · rintro ⟨ys, mem, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (spec _ _ _).mp mem
    exact ⟨w, hw, eq _⟩
  rintro ⟨w, hw, rfl⟩
  exact ⟨_, (spec _ _ _).mpr ⟨w, hw, rfl⟩, (eq _).symm⟩

theorem Projections.floors (proj : Projections W eval) : Floors W eval :=
  proj.payoffTable.floors

theorem Projections.winners (proj : Projections W eval) : Winners W eval :=
  proj.payoffTable.winners

/-- All signed claims in the proposed assignment hold in a common world. -/
def Fits (W : WorldStream World) (eval : World → Φ → ℚ) (n : ℕ) (row : List (Φ × Bool)) : Prop :=
  ∃ w ∈ W.atDay n, ∀ e ∈ row, eval w e.1 = if e.2 then 1 else 0

private def expand (x : Φ) (rs : List (List (Φ × Bool))) :=
  rs.flatMap fun r => [(x, false) :: r, (x, true) :: r]

private def assignments (xs : List Φ) := xs.foldr expand [[]]

open Primrec in
private theorem assignments_prim : Primrec (assignments (Φ := Φ)) := by
  have tagged (v : Bool) : Primrec₂ fun x : Φ => fun r : List (Φ × Bool) => (x, v) :: r :=
    list_cons.comp (fst.pair (.const v)) snd
  have step : Primrec₂ (expand (Φ := Φ)) :=
    list_flatMap snd (list_cons.comp ((tagged false).comp (fst.comp fst) snd)
      (list_cons.comp ((tagged true).comp (fst.comp fst) snd) (.const []))).to₂
  exact list_foldr Primrec.id (const [[]]) (step.comp (fst.comp snd) (snd.comp snd)).to₂

omit [Primcodable Φ] in
private theorem mem_assignments (xs : List Φ) (row : List (Φ × Bool)) :
    row ∈ assignments xs ↔ row.map Prod.fst = xs := by
  induction xs generalizing row with
  | nil => simp [assignments]
  | cons x xs ih =>
    change row ∈ expand x (assignments xs) ↔ _
    simp only [expand, List.mem_flatMap, ih, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨r, eq, rfl | rfl⟩ <;> simp [eq]
    cases row with
    | nil => simp
    | cons u row =>
      obtain ⟨y, v⟩ := u
      simp only [List.map_cons, List.cons.injEq]
      rintro ⟨rfl, eq⟩
      refine ⟨row, eq, ?_⟩
      cases v <;> simp

private def readRow (row : List (Φ × Bool)) : List ℚ := row.map fun e => if e.2 then 1 else 0

private theorem readRow_prim : Primrec (readRow (Φ := Φ)) :=
  Primrec.list_map .id (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .snd) (.const true))
    (.const 1) (.const 0)).to₂

open Computable in
private theorem boolean_rows
    (test : ComputablePred fun p : ℕ × List (Φ × Bool) => Fits W eval p.1 p.2) :
    ∃ rows : ℕ → List Φ → List (List ℚ), Computable₂ rows ∧ ∀ n xs ys,
      ys ∈ rows n xs ↔ ∃ r, r.map Prod.fst = xs ∧ Fits W eval n r ∧ ys = readRow r := by
  obtain ⟨ok, comp, eq⟩ := ComputablePred.computable_iff.mp test
  let emit (p : ℕ × List Φ) (r : List (Φ × Bool)) :=
    bif ok (p.1, r) then [readRow r] else []
  have input : Computable fun p : ℕ × List Φ => assignments p.2 :=
    assignments_prim.to_comp.comp snd
  have send : Computable₂ emit :=
    (comp.comp ((fst.comp fst).pair snd)).cond
      (list_cons.comp (readRow_prim.to_comp.comp snd) (const [])) (const [])
  refine ⟨fun n xs => (assignments xs).flatMap (emit (n, xs)), collect [] input send, ?_⟩
  intro n xs ys
  rw [List.mem_flatMap]
  apply exists_congr
  intro r
  have accept : Fits W eval n r ↔ ok (n, r) = true := Iff.of_eq (congrFun eq (n, r))
  rw [mem_assignments, accept]
  cases ans : ok (n, r) <;> simp [emit, ans]

omit [Primcodable Φ] in
private theorem pattern_iff
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1)
    (n : ℕ) (xs : List Φ) (ys : List ℚ) :
    (∃ r, r.map Prod.fst = xs ∧ Fits W eval n r ∧ ys = readRow r) ↔
      ∃ w ∈ W.atDay n, ys = xs.map (eval w) := by
  constructor
  · rintro ⟨r, rfl, ⟨w, hw, eq⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [readRow, List.map_map]
    exact List.map_congr_left fun e he => (eq e he).symm
  rintro ⟨w, hw, rfl⟩
  let record (x : Φ) := (x, decide (eval w x = 1))
  have read (x : Φ) : eval w x = if (record x).2 then 1 else 0 := by
    rcases bits w (W.anti (Nat.zero_le n) hw) x with h | h <;> simp [record, h]
  refine ⟨xs.map record, ?_, ⟨w, hw, ?_⟩, ?_⟩
  · simp [record, Function.comp_def]
  · intro e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact read x
  · rw [readRow, List.map_map]
    exact List.map_congr_left fun x _ => read x

/-- For Boolean evidence, decide simultaneous finite assignments. Checking
each claim separately would miss dependencies between the claims. -/
theorem projections_of_boolean
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1)
    (test : ComputablePred fun p : ℕ × List (Φ × Bool) => Fits W eval p.1 p.2) :
    Projections W eval := by
  obtain ⟨rows, comp, spec⟩ := boolean_rows test
  exact ⟨rows, comp, fun n xs ys => (spec n xs ys).trans (pattern_iff bits n xs ys)⟩

open Computable in
/-- Without any decision procedure, list the candidate assignments and
compute the payoff of each. Feasibility is the only remaining test. -/
theorem boolean_candidates
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    ∃ (rows : Order Φ → List (List (Φ × Bool))) (pay : Order Φ → List (Φ × Bool) → ℚ),
      Computable rows ∧ Computable₂ pay ∧ ∀ n o v,
      (∃ w ∈ W.atDay n, v = value (eval w) (shares o)) ↔
        ∃ r ∈ rows o, Fits W eval n r ∧ v = pay o r := by
  classical
  let names (o : Order Φ) := o.map Prod.fst
  let pay (o : Order Φ) (r : List (Φ × Bool)) :=
    value (quote (names o, readRow r)) (shares o)
  have cn : Primrec names := Primrec.list_map .id (Primrec.fst.comp .snd)
  have cp : Computable₂ pay := (price_computable quote_prim.to_comp).comp
    ((cn.to_comp.comp fst).pair (readRow_prim.to_comp.comp snd)) fst
  refine ⟨_, pay, (assignments_prim.comp cn).to_comp, cp, fun n o v => ?_⟩
  have eq (p : Φ → ℚ) : value (quote (names o, (names o).map p)) (shares o) =
      value p (shares o) :=
    quote_value p _ _ fun u hu => List.mem_map.mpr ⟨u, hu, rfl⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨r, name, fit, read⟩ :=
      (pattern_iff bits n (names o) _).mpr ⟨w, hw, rfl⟩
    refine ⟨r, (mem_assignments _ _).mpr name, fit, ?_⟩
    unfold pay
    rw [← read, eq]
  rintro ⟨r, mem, fit, rfl⟩
  obtain ⟨w, hw, read⟩ :=
    (pattern_iff bits n (names o) _).mp ⟨r, (mem_assignments _ _).mp mem, fit, rfl⟩
  refine ⟨w, hw, ?_⟩
  unfold pay
  rw [read, eq]

end Rati.LogicalInduction.Universal.Effective
