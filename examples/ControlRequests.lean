/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSharing
import Mathlib.Data.Fintype.Pi

/-!
# Should the controller remember the request or just the answer?

The requested intervention is an arbitrary Boolean function on contexts.
After the first tick its input is erased, and after the second the device
must give the requested answer. Revealing the context one tick earlier
reduces the required number of boundary register states from 2^|E| to two.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Requests

open ControlFactors

variable {E M : Type}

inductive Stage (E : Type) where
  | input (q : E → Bool) (e : E)
  | ready (e : E)
  | result (b : Bool)

inductive Signal (E : Type) where
  | load (q : E → Bool) (e : Option E)
  | query (e : E)
  | off

def device (E : Type) (early : Bool) : Plant (Stage E) (Signal E) Bool where
  sense
    | .input q e => .load q (if early then some e else none)
    | .ready e => .query e
    | .result _ => .off
  advance s a := match s with
    | .input _ e => .ready e
    | _ => .result a

def prefixPlan (E : Type) : Plan (Signal E) Bool 1 := .step (fun _ => false) (fun _ => .done)

def read (_ : E) : Stage E → Bool
  | .result b => b
  | _ => false

def handles (E M : Type) (early : Bool) :=
  (device E early).Serves (V := fun _ => Bool) (prefixPlan E) Stage.input read id M 1

private theorem attainable (early : Bool) (q : E → Bool) :
    q ∈ (device E early).menu 1 Stage.ready (V := fun _ => Bool) read := by
  let send : Signal E → Bool
    | .query e => q e
    | _ => false
  exact ⟨.step send (fun _ => .done), rfl⟩

variable [Nonempty E] [Nonempty M]

theorem late : handles E M false ↔ Nonempty ((E → Bool) ↪ M) := by
  unfold handles
  rw [Plant.serves_iff (device E false) (prefixPlan E) Stage.input (V := fun _ => Bool)
    read id M 1 (start := Stage.ready) (signal := fun q => [.load q none])
    (clean := fun _ _ => rfl) (hidden := fun _ _ => rfl)]
  constructor
  · rintro ⟨_, _, ⟨f⟩⟩
    exact ⟨⟨fun q => f ⟨q, q, rfl⟩, fun _ _ e => congrArg Subtype.val (f.injective e)⟩⟩
  · rintro ⟨f⟩
    refine ⟨attainable _, ?_, ⟨⟨fun x => f x.val,
      fun _ _ eq => Subtype.ext (f.injective eq)⟩⟩⟩
    intro x y eq
    cases eq
    rfl

/-- The menu of entire tables, including programs that implement a
different response to the request than the one on the label. -/
def offered (E M : Type) (early : Bool) :=
  (device E early).services (V := fun _ => Bool) (prefixPlan E) Stage.input read M 1

omit [Nonempty E] in
/-- With early access to both inputs, one bit suffices for every table. -/
theorem early_all (slot : Nonempty (Bool ↪ M)) : offered E M true = Set.univ := by
  obtain ⟨f⟩ := slot
  have seen : Function.Injective (fun i : (E → Bool) × E =>
      (prefixPlan E).readings (device E true) (Stage.input i.1 i.2)) := by
    rintro ⟨q, x⟩ ⟨r, y⟩ eq
    change [Signal.load q (some x)] = [.load r (some y)] at eq
    cases eq
    rfl
  refine Set.eq_univ_of_forall fun response => ?_
  refine (Plant.serves_iff_injective (start := Stage.ready) (clean := fun _ _ => rfl)
    _ _ _ read (rows response) M 1 seen).mpr ?_
  refine ⟨fun m _ => Function.invFun f m, fun _ => attainable _ _, fun q e =>
    ⟨f (response (q, e)), ?_⟩⟩
  exact Function.leftInverse_invFun f.injective _

theorem early : handles E M true ↔ Nonempty (Bool ↪ M) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  unfold handles
  constructor
  · intro ok
    obtain ⟨f⟩ := Plant.Serves.value_bound (start := Stage.ready)
      (clean := fun _ _ => rfl) _ _ _ _ _ _ _ ok e₀
    exact ⟨⟨fun b => f ⟨b, fun _ => b, rfl⟩,
      fun _ _ e => congrArg Subtype.val (f.injective e)⟩⟩
  · intro slot
    change (fun p : (E → Bool) × E => p.1 p.2) ∈ offered E M true
    rw [early_all slot]
    exact Set.mem_univ _

private def signal (q : E → Bool) := [Signal.load q none]

private theorem late_tables :
    offered E M false = tables M signal (V := fun _ => Bool) Set.univ := by
  unfold offered
  rw [Plant.services_eq (device E false) (prefixPlan E) Stage.input read M 1
    (start := Stage.ready) (signal := signal)
    (clean := fun _ _ => rfl) (hidden := fun _ _ => rfl)]
  exact congrArg _ (Set.eq_univ_of_forall (attainable false))

omit [Nonempty E] in
private theorem varies (e : E) : Varies (V := fun _ : E => Bool) Set.univ e :=
  ⟨⟨fun _ => false, trivial⟩, ⟨fun _ => true, trivial⟩, Bool.false_ne_true⟩

/-- One slot. The independently replaceable coordinates are columns. -/
theorem columns [Unique M] (B : Set ((E → Bool) × E)) :
    Cut (offered E M false) B ↔ ∀ i j e, (i, e) ∈ B ↔ (j, e) ∈ B := by
  rw [late_tables, tables_of_one, cut_freeTables_iff]
  exact ⟨fun h i j e => h.2 i j rfl e (varies e),
    fun h => ⟨fun _ _ _ _ _ => trivial, fun i j _ e _ => h i j e⟩⟩

/-- More slots can destroy independence. Every nontrivial cut fails. -/
theorem coupled [Finite M] [Nontrivial M] (small : Nonempty (Option M ↪ (E → Bool)))
    (B : Set ((E → Bool) × E)) : Cut (offered E M false) B ↔ B = Set.univ ∨ B = ∅ := by
  obtain ⟨f⟩ := small
  have inj : Function.Injective (signal (E := E)) := by
    intro x y same
    simpa [signal] using same
  have many : Nonempty (Option M ↪ Set.range (signal (E := E))) :=
    ⟨f.trans ⟨Set.rangeFactorization signal, fun _ _ eq => inj (congrArg Subtype.val eq)⟩⟩
  have rich : Nonempty (Option M ↪ (Set.univ : Set (E → Bool))) :=
    ⟨⟨fun a => ⟨f a, trivial⟩, fun _ _ eq => f.injective (congrArg Subtype.val eq)⟩⟩
  rw [late_tables, cut_tables_iff many rich]
  refine or_congr ⟨fun h => Set.eq_univ_of_forall fun p => h p.1 p.2 (varies _),
    fun eq _ _ _ => eq.symm ▸ trivial⟩ ⟨fun h => Set.eq_empty_of_forall_notMem
      fun p => h p.1 p.2 (varies _), fun eq _ _ _ => ?_⟩
  simp [eq]

/-- Once the register can hold the request, all cells are independent. -/
theorem late_all (slot : Nonempty ((E → Bool) ↪ M)) : offered E M false = Set.univ := by
  obtain ⟨f⟩ := slot
  rw [late_tables, tables_of_room (.inr ⟨(Function.Embedding.subtype _).trans f⟩)]
  refine Set.eq_univ_of_forall fun _ => ⟨fun _ => trivial, ?_⟩
  intro x y same
  have : x = y := by simpa [signal] using same
  rw [this]

/-- The same eight entries have two blocks, one block and eight blocks
as the register increases. Both intermediate capacities give one block. -/
theorem two_contexts (B : Set ((Bool → Bool) × Bool)) :
    (Cut (offered Bool Unit false) B ↔ ∀ i j e, (i, e) ∈ B ↔ (j, e) ∈ B) ∧
    (Cut (offered Bool (Fin 2) false) B ↔ B = Set.univ ∨ B = ∅) ∧
    (Cut (offered Bool (Fin 3) false) B ↔ B = Set.univ ∨ B = ∅) ∧
    Cut (offered Bool (Fin 4) false) B := by
  refine ⟨columns B, coupled (Function.Embedding.nonempty_of_card_le (by simp)) B,
    coupled (Function.Embedding.nonempty_of_card_le (by simp)) B, ?_⟩
  rw [late_all (Function.Embedding.nonempty_of_card_le (by simp))]
  exact fun _ _ _ _ => trivial

end Rati.Physics.Embedded.Requests
