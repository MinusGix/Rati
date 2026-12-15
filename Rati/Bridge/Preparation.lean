/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.TimingMemory

/-!
# Paying to prepare a persistent record

One opponent returns, while strangers can have either type. All encounters
use the same assignment of delays. Setup can probe the regular opponent,
derive its response, benchmark a reference, or time a cooperative trial.
Only the purchased outputs are available for constructing the record.
-/

namespace Rati.Bridge.ProgramChoice.Preparation

open Deadline Rati.LogicalInduction.Decision

/-- First bit is the regular opponent's response to defection. Second
bit says which type is fast. Both bits can vary independently. -/
abbrev World := Bool × Bool

def opponent (kind : Bool) : Opponent := if kind then .kind else .fair

/-- A two-level simulation finishes for the fast type only. -/
def quick (layout kind input : Bool) : Option Bool :=
  simulate 2 (if layout = kind then 0 else 5) (opponent kind) input

theorem quick_eq (l k x : Bool) :
    quick l k x = if l = k then some (reply (opponent k) x) else none := by
  cases l <;> cases k <;> cases x <;> rfl

/-- A successful trial against a fixed defector and a completed search
give exactly the same bit. The proof object itself is discarded. -/
def trial (k : Bool) : Bool := decide (remember .D (opponent k) = .C)
def derived (k : Bool) := proveReply 3 (opponent k)

theorem evidence (k : Bool) : trial k = k ∧ derived k = k := by
  cases k <;> decide +kernel

/-- A known FairBot is slow precisely when the cooperator is fast. -/
def benchmark (l : Bool) := (quick l false true).isNone

/-- Cooperating reveals no preference. Timing this encounter gives the
parity of the two unknown bits. -/
def timing (w : World) := (quick w.2 w.1 true).isNone

theorem observations (w : World) :
    benchmark w.2 = w.2 ∧ timing w = (w.1 ^^ w.2) := by
  obtain ⟨a, b⟩ := w
  cases a <;> cases b <;> decide +kernel

inductive Source
  | skip
  | observe
  | search
  deriving DecidableEq, Repr

structure Kit where
  source : Source := .skip
  reference : Bool := false
  time : Bool := false
  deriving DecidableEq, Repr

namespace Kit

variable (k : Kit)

def answer : Bool → Bool :=
  match k.source with
  | .skip => fun _ => false
  | .observe => trial
  | .search => derived

abbrev Transcript := Bool × Bool × Bool

def collect (w : World) : Transcript :=
  (k.answer w.1, k.reference && benchmark w.2, k.time && timing w)

def knowsAnswer := decide (k.source ≠ .skip) || (k.reference && k.time)
def knowsLayout := k.reference || (decide (k.source ≠ .skip) && k.time)

/-- Setup can compile either missing quantity by combining the others. -/
def recover (t : Transcript) : World :=
  (if k.source = .skip then t.2.1 ^^ t.2.2 else t.1,
   if k.reference then t.2.1 else t.1 ^^ t.2.2)

theorem recover_eq (w : World) :
    (k.knowsAnswer → (k.recover (k.collect w)).1 = w.1) ∧
    (k.knowsLayout → (k.recover (k.collect w)).2 = w.2) := by
  obtain ⟨src, r, t⟩ := k
  obtain ⟨a, b⟩ := w
  cases src <;> cases r <;> cases t <;> cases a <;> cases b <;> decide +kernel

/-- Any computation of the purchased transcript, including a nonlinear
encoding, must respect these indistinguishabilities. -/
theorem missing_answer (h : k.knowsAnswer = false) :
    ∃ i j, k.collect (false, i) = k.collect (true, j) := by
  obtain ⟨src, r, t⟩ := k
  cases src <;> cases r <;> cases t <;>
    first | contradiction | exact ⟨false, false, rfl⟩ | exact ⟨false, true, rfl⟩

theorem missing_layout (h : k.knowsLayout = false) :
    ∃ i j, k.collect (i, false) = k.collect (j, true) := by
  obtain ⟨src, r, t⟩ := k
  cases src <;> cases r <;> cases t <;>
    first | contradiction | exact ⟨false, false, rfl⟩ | exact ⟨false, true, rfl⟩

theorem missing_both (ha : k.knowsAnswer = false) (hb : k.knowsLayout = false) :
    k.collect (false, true) = k.collect (true, false) := by
  obtain ⟨src, r, t⟩ := k
  cases src <;> cases r <;> cases t <;> first | contradiction | rfl

end Kit

/-- The online instruction is selected before a match. Inspection and
external probes each return only the specified response. -/
inductive Mode
  | lookup
  | simulate
  | prove
  | probe
  deriving DecidableEq, Repr

def Mode.signal (m : Mode) (l a : Bool) : Option Bool :=
  match m with
  | .lookup => none
  | .simulate => quick l a false
  | .prove => some (derived a)
  | .probe => some (trial a)

/-- All modes must attain the payoff of the original modal program. -/
def Correct {M : Type} (store : World → M) (regular fresh : Mode)
    (readR readF : M → Option Bool → ActionPD) : Prop :=
  (∀ w, pay (opponent w.1) (install (readR (store w) (regular.signal w.2 w.1))) =
    pay (opponent w.1) .prudent) ∧
  (∀ w a, pay (opponent a) (install (readF (store w) (fresh.signal w.2 a))) =
    pay (opponent a) .prudent)

theorem optimal (a : Bool) (act : ActionPD) :
    pay (opponent a) (install act) = pay (opponent a) .prudent ↔ act = move (!a) := by
  cases a <;> exact optimal_iff _ _

end Rati.Bridge.ProgramChoice.Preparation
