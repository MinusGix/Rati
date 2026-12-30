/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfilePrefix
import Rati.LogicalInduction.CompactExistenceRational

/-!
# Executable branch tests on rational price paths

A finite predicate on lists of natural numbers becomes one trader
with a one-unit loss bound. It reads just the diagonal through today.
A rejection of any prefix recurs at arbitrarily late dates. A path
that passes every prefix incurs no orders at all.

Primitive recursion is uniform in the problem index. Decoding a
branch from safe prices and realizing prices from a branch both
preserve computability.
-/

namespace Rati.LogicalInduction.Compact.ComputableSearch

open Finset OpenFrontier Universal.Effective
open Profile (Path Strategy pad history)
open Rati.LogicalInduction.Compact.Existence (Admits rational digits propose node Through)
open scoped Universal.Groups.Program

variable {α : Type*} {accept : α → List ℕ → Bool} {P Q : Path} {n : ℕ}

def Solves (t : Strategy) (P : Path) : Prop :=
  Admits rational P ∧ ¬ ExploitsStream bits bitPayoff P (t P)

def Solvable (t : Strategy) : Prop := ∃ P, Solves t P

/-- A single program takes an index and a chronological price prefix
and returns a finite list of claim and quantity pairs. -/
def Primitive [Primcodable α] (t : α → Strategy) : Prop :=
  ∃ program : α → List ℚ → Order ℕ, Primrec₂ program ∧
    ∀ a P n, shares (program a (history P n)) = t a P n

def ask (accept : α → List ℕ → Bool) (a : α) (P : Path) (n : ℕ) : Bool :=
  !accept a (node (digits P) n.unpair.1)

def trade (accept : α → List ℕ → Bool) (a : α) (P : Path) : Trader ℕ ℚ :=
  Pulse.trade (ask accept a P) P

def checkOrder (accept : α → List ℕ → Bool) (a : α) (xs : List ℚ) : Order ℕ :=
  Pulse.order (ask accept a (pad xs)) (pad xs) (xs.length - 1)

theorem agree (accept : α → List ℕ → Bool) (a : α) (eq : ∀ i ≤ n, P i i = Q i i) :
    trade accept a P n = trade accept a Q n := by
  refine Pulse.congr (fun i le => ?_) eq
  rw [ask, ask, Existence.prior (n := i) (P := P) (Q := Q)
    (fun j lt => eq j (lt.le.trans le))]

theorem causal (accept : α → List ℕ → Bool) (a : α) : IsCausal (trade accept a) :=
  fun _ _ _ eq => agree accept a fun _ le => congrFun (eq _ le) _

theorem locality (accept : α → List ℕ → Bool) (a : α) : Profile.Local (trade accept a) :=
  fun n x => ⟨(range (n + 1)).image (fun i => (i, i)), fun y eq =>
    agree accept a (P := Function.curry x) (Q := Function.curry y) fun _ le =>
      eq _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le le)))⟩

theorem funded (accept : α → List ℕ → Bool) (a : α) : Profile.Funded (trade accept a) :=
  fun _ => Pulse.floor _ _

theorem checkOrder_eq (accept : α → List ℕ → Bool) (a : α) (P : Path) (n : ℕ) :
    shares (checkOrder accept a (history P n)) = trade accept a P n := by
  have len : (history P n).length - 1 = n := by simp [history]
  rw [checkOrder, len, Pulse.shares_order]
  exact agree accept a (P := pad (history P n)) fun _ le => Profile.readback P le

theorem safe_iff (accept : α → List ℕ → Bool) (a : α) (P : Path) :
    ¬ ExploitsStream bits bitPayoff P (trade accept a P) ↔
      ∀ n, accept a (node (digits P) n) = true := by
  rw [trade, Pulse.wins, ← Profile.quiet_iff]
  constructor
  · rintro ⟨N, off⟩ k
    simpa [ask] using off (Nat.pair k N) (Nat.right_le_pair ..)
  exact fun ok => ⟨0, fun n _ => by simp [ask, ok]⟩

/-- Every safe path is silent, including on the first date. -/
theorem silent_iff (accept : α → List ℕ → Bool) (a : α) (P : Path) :
    ¬ ExploitsStream bits bitPayoff P (trade accept a P) ↔ trade accept a P = 0 := by
  constructor
  · intro safe
    have all := (safe_iff accept a P).mp safe
    funext n
    exact Pulse.off (by simp [ask, all])
  intro idle win
  obtain ⟨i, w, _, high⟩ := win.2 0
  simp [idle, worldProfit, dayProfit] at high

/-- No prefix-closure assumption is needed. -/
theorem solvable_iff (accept : α → List ℕ → Bool) (a : α) :
    Solvable (trade accept a) ↔ Through (fun xs => accept a xs = true) := by
  constructor
  · rintro ⟨P, _, safe⟩
    exact ⟨digits P, (safe_iff _ _ _).mp safe⟩
  rintro ⟨b, good⟩
  refine ⟨_, Existence.proposal b, (safe_iff _ _ _).mpr ?_⟩
  rw [Existence.digits_propose]
  exact good

theorem node_range (b : ℕ → ℕ) (n : ℕ) : (List.range n).map b = node b n := by
  apply List.ext_getElem <;> simp [node]

open Primrec in
theorem digit_prim : Primrec (fun p : ℚ => p.den - 1) :=
  nat_sub.comp Universal.Groups.Program.den_prim (const 1)

open Primrec in
theorem price_prim : Primrec (fun n : ℕ => ((n + 1 : ℕ) : ℚ)⁻¹) := by
  refine (Universal.Groups.Program.mkRat_prim.comp (const 1) succ).of_eq ?_
  intro n
  simp [Rat.mkRat_eq_divInt, Rat.divInt_eq_div]

/-- Solvability by computable prices is equivalent to the existence
of a computable branch. Even computability of the diagonal suffices. -/
theorem computable_iff (accept : α → List ℕ → Bool) (a : α) :
    (∃ P : Path, Solves (trade accept a) P ∧ Computable (fun i => P i i)) ↔
      ∃ b : ℕ → ℕ, Computable b ∧ ∀ n, accept a (node b n) = true := by
  constructor
  · rintro ⟨P, ⟨_, safe⟩, comp⟩
    exact ⟨digits P, digit_prim.to_comp.comp comp, (safe_iff _ _ _).mp safe⟩
  rintro ⟨b, comp, good⟩
  refine ⟨propose b, ⟨Existence.proposal b, (safe_iff _ _ _).mpr ?_⟩, price_prim.to_comp.comp comp⟩
  rw [Existence.digits_propose]
  exact good

variable [Primcodable α]

open Primrec in
theorem ask_prim (ok : Primrec₂ accept) :
    Primrec₂ fun (z : α × List ℚ) i => ask accept z.1 (pad z.2) i := by
  have depth : Primrec fun z : (α × List ℚ) × ℕ => z.2.unpair.1 := fst.comp (unpair.comp snd)
  have ds : Primrec₂ fun (z : (α × List ℚ) × ℕ) i => digits (pad z.1.2) i :=
    digit_prim.comp ((list_getD 0).comp (snd.comp (fst.comp fst)) snd)
  have xs := list_map (list_range.comp depth) ds
  exact (Primrec.not.comp (ok.comp (fst.comp fst) xs)).of_eq fun z => by
    simp only [ask, node_range]

open Primrec in
theorem checkOrder_prim (ok : Primrec₂ accept) : Primrec₂ (checkOrder accept) := by
  let M (z : α × List ℚ) := pad z.2
  have diag : Primrec₂ fun z i => M z i i := (list_getD 0).comp (snd.comp fst) snd
  exact (Pulse.order_prim (M := M) (ask_prim ok) diag).comp Primrec.id
    (nat_sub.comp (list_length.comp snd) (const 1))

theorem primitive (ok : Primrec₂ accept) : Primitive (trade accept) :=
  ⟨checkOrder accept, checkOrder_prim ok, checkOrder_eq accept⟩

open Computable in
/-- On a computable diagonal the realized orders belong to the
ordinary class of date-computable schedules. -/
theorem Primitive.mem {t : α → Strategy} (h : Primitive t) (a : α)
    (diag : Computable fun i => P i i) : t a P ∈ schedules ℕ := by
  obtain ⟨program, ok, eq⟩ := h
  have step : Computable₂ fun (_ : ℕ) (v : ℕ × List ℚ) => v.2 ++ [P v.1 v.1] :=
    Primrec.list_concat.to_comp.comp (snd.comp snd) (diag.comp (fst.comp snd))
  have build : Computable fun n => (List.range n).map fun i => P i i := by
    refine (nat_rec Computable.id (const []) step).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, ← ih]; rfl
  exact ⟨_, ok.to_comp.comp (const a) (build.comp succ), eq a P⟩

end Rati.LogicalInduction.Compact.ComputableSearch
