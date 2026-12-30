/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderValue
import Rati.LogicalInduction.UniversalDepth

/-!
# One primitive recursive trader tests a static market

Cycle through finite holdings with certified slack in their downside
bound. Each day trade only the difference from the previous holding.
At fixed prices the resulting profit in each world is exactly the
one-day profit of the new holding. Every order risking at most one
appears at half size, giving the strict slack needed for recognition.

No procedure for recognizing positive gains is required. A witness
world can be chosen separately for each realized holding.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program
open Groups.Program (sub_prim)

variable {Φ World : Type*} {s : Set World} {eval : World → Φ → ℚ} {p : Φ → ℚ}

namespace Static

open Primrec in
/-- Try one code and one finite certificate per date. Failed checks
simply return the distinguished admissible element. -/
theorem enumerate {α : Type*} [Primcodable α] {pred : α → Prop}
    (re : REPred pred) {d : α} (ok : pred d) :
    ∃ h : ℕ → α, Primrec h ∧ ∀ x, pred x ↔ ∃ n, h n = x := by
  classical
  obtain ⟨r, test, spec⟩ := re_iff_exists_prim.mp re
  let read (n : ℕ) := (Encodable.decode n.unpair.1).getD d
  have candidate : Primrec read :=
    option_getD.comp (Primrec.decode.comp (fst.comp unpair)) (const d)
  let h (n : ℕ) := if r (read n) n.unpair.2 then read n else d
  have prim : Primrec h :=
    Primrec.ite (test.comp candidate (snd.comp unpair)) candidate (const d)
  refine ⟨h, prim, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨t, cert⟩ := (spec x).mp hx
    exact ⟨Nat.pair (Encodable.encode x) t, by simp [h, read, cert]⟩
  rintro ⟨n, rfl⟩
  unfold h
  split
  · next cert => exact (spec _).mpr ⟨_, cert⟩
  exact ok

/-- Reverse every position of an order without normalizing its list. -/
def undo (o : Order Φ) : Order Φ := o.map fun u => (u.1, 0 - u.2)

theorem shares_undo (o : Order Φ) : shares (undo o) = -shares o := by
  induction o with
  | nil => simp [undo]
  | cons u o ih =>
    change shares ((u.1, 0 - u.2) :: undo o) = _
    simp [ih, Finsupp.single_neg, add_comm]

private def trades (h : ℕ → Order Φ) (n : ℕ) : Order Φ :=
  h n ++ undo (Nat.casesOn n [] h)

private theorem holdings (h : ℕ → Order Φ) (n : ℕ) :
    ∑ i ∈ range (n + 1), shares (trades h i) = shares (h n) := by
  induction n with
  | zero => simp [trades, shares_append, shares_undo]
  | succ n ih =>
    rw [sum_range_succ, ih, trades, shares_append, shares_undo]
    change shares (h n) + (shares (h (n + 1)) + -shares (h n)) = _
    abel

variable [Primcodable Φ]

open Primrec in
theorem undo_prim : Primrec (undo (Φ := Φ)) :=
  list_map Primrec.id ((fst.comp snd).pair (sub_prim.comp (const 0) (snd.comp snd))).to₂

open Primrec in
private theorem trades_prim {h : ℕ → Order Φ} (prim : Primrec h) : Primrec (trades h) :=
  list_append.comp prim (undo_prim.comp (nat_casesOn₁ [] prim))

private def eligible (s : Set World) (eval : World → Φ → ℚ) (p : Φ → ℚ) (o : Order Φ) : Prop :=
  StrictFloor (.const s) eval 0 o (value p (shares o) - 1)

open Computable in
private theorem recognize (floors : Floors (.const s) eval) (comp : Computable p) :
    REPred (eligible s eval p) := by
  have marks : Computable₂ (fun (_ : Order Φ) => p) := comp.comp snd
  have price : Computable (fun o : Order Φ => value p (shares o)) :=
    (price_computable marks).comp Computable.id Computable.id
  exact re_comp (f := fun o : Order Φ => ((0 : ℕ), o, value p (shares o) - 1))
    floors ((const 0).pair (Computable.id.pair
    (sub_prim.to_comp.comp price (const 1))))

omit [Primcodable Φ] in
private theorem half {q : Portfolio Φ ℚ}
    (risk : ∀ w ∈ s, -1 ≤ portfolioProfit (fun _ => p) eval q w 0)
    {o : Order Φ} (eq : shares o = (1 / 2 : ℚ) • q) : eligible s eval p o := by
  refine ⟨value p (shares o) - 1 / 2, by linarith, fun w hw => ?_⟩
  have bound := risk w hw
  rw [profit_value] at bound
  rw [eq, value_smul, value_smul]
  linarith

end Static

open Static

variable [Primcodable Φ]

/-- One primitive recursive sequence of daily orders keeps risk strictly
below one and realizes every unit-risk portfolio at half size. -/
theorem static_holdings (floors : Floors (.const s) eval) (comp : Computable p) :
    ∃ u : ℕ → Order Φ, Primrec u ∧
      (∀ n, ∃ b > (-1 : ℚ), ∀ w ∈ s,
        b ≤ worldProfit (fun _ => p) eval (fun i => shares (u i)) w n) ∧
      ∀ q : Portfolio Φ ℚ, (∀ w ∈ s, -1 ≤ portfolioProfit (fun _ => p) eval q w 0) →
        ∃ n, ∀ w, worldProfit (fun _ => p) eval (fun i => shares (u i)) w n =
          portfolioProfit (fun _ => p) eval q w 0 / 2 := by
  have empty : eligible s eval p [] := ⟨0, by simp, fun _ _ => by simp⟩
  obtain ⟨h, prim, range⟩ := enumerate (recognize floors comp) empty
  refine ⟨trades h, trades_prim prim, fun n => ?_, fun q risk => ?_⟩
  · obtain ⟨d, strict, low⟩ := (range (h n)).mpr ⟨n, rfl⟩
    refine ⟨d - value p (shares (h n)), by linarith only [strict], fun w hw => ?_⟩
    rw [const_profit, holdings, profit_value]
    linarith only [low w hw]
  obtain ⟨o, eq⟩ := shares_surjective ((1 / 2 : ℚ) • q)
  obtain ⟨n, hn⟩ := (range o).mp (half risk eq)
  refine ⟨n, fun w => ?_⟩
  rw [const_profit, holdings, hn, eq, portfolioProfit_smul]
  ring

/-- A single test suffices. It depends on the static problem and its
floor recognizer, and needs no information about attainable gains. -/
theorem static_test (floors : Floors (.const s) eval) (comp : Computable p) :
    ∃ u : ℕ → Order Φ, Primrec u ∧
      (¬ ExploitsStream (.const s) eval (fun _ => p) (fun i => shares (u i)) ↔
        IsLogicalInductorStream (.const s) eval Set.univ (fun _ => p)) := by
  obtain ⟨u, prim, low, visits⟩ := static_holdings floors comp
  refine ⟨u, prim, fun quiet => ?_, fun safe => safe _ trivial⟩
  have floor : BoundedBelowStream (.const s) eval (fun _ => p) (fun i => shares (u i)) := by
    refine ⟨1, fun n w hw => ?_⟩
    obtain ⟨_, strict, risk⟩ := low n
    exact strict.le.trans (risk w hw)
  have bounded : ¬ UnboundedAboveStream (.const s) eval (fun _ => p)
      (fun i => shares (u i)) := fun big => quiet ⟨floor, big⟩
  unfold UnboundedAboveStream at bounded
  push Not at bounded
  obtain ⟨K, upper⟩ := bounded
  refine li_of_centered (K := 2 * K) ?_
  intro q risk w hw
  obtain ⟨n, same⟩ := visits q risk
  have high := upper n w hw
  rw [same] at high
  linarith

/-- **Static equivalence.** Recognizable strict floors and computable
constant prices suffice, even with unbounded payoffs or an empty world set. -/
theorem static_iff (floors : Floors (.const s) eval) (comp : Computable p) :
    IsLogicalInductorStream (.const s) eval (schedules Φ) (fun _ => p) ↔
      IsLogicalInductorStream (.const s) eval Set.univ (fun _ => p) := by
  refine ⟨fun safe => ?_, fun safe T _ => safe T trivial⟩
  obtain ⟨u, prim, test⟩ := static_test floors comp
  exact test.mp (safe _ ⟨u, prim.to_comp, fun _ => rfl⟩)

end Rati.LogicalInduction.Universal.Effective
