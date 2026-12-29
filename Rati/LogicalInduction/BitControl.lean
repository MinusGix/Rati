/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitIteration
public import Rati.LogicalInduction.BitArithmetic

/-!
# Encoding an arbitrary finite binary control table

A command specifies a new state, the symbol to write and the direction
of motion. There is also a halt command. The code of a table is a binary
integer. A state is represented by a list of its unary length. Random
access to the table is implemented by iterating the ordinary unpairing
function once per state tick.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

open Clock

def blanks (n : ℕ) := List.replicate n.size false

variable {α : Type} [Packed α]

theorem Fast.unpair {f : α → ℕ} (hf : Fast f) : Fast (fun x => (f x).unpair) := by
  have a : Fast Nat.unpair := by
    apply Fast.basic .unpair (plus (times (num 2) arg) (num 1)) (fun _ => rfl)
    intro n
    have h := Nat.size_le_size (Nat.unpair_left_le n)
    have k := Nat.size_le_size (Nat.unpair_right_le n)
    change size (n.unpair.1, n.unpair.2) ≤ _
    simp only [size_pair, size_nat, atSize]
    omega
  exact a.comp hf

theorem fast_blanks : Fast blanks := by
  apply Fast.basic .blanks (times (num 2) arg) (fun _ => rfl)
  intro n
  change size (blanks n) ≤ _
  simp only [blanks, size_word, List.length_replicate, atSize, size_nat]
  omega

namespace Tape

abbrev Bits := List Bool
abbrev Action := Option (ℕ × Bool × Bool)
abbrev Row := Action × Action
abbrev Table := List Row

def marker : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^n

@[simp] theorem marker_size (n : ℕ) : (marker n).size = n := by
  cases n <;> simp [marker, Nat.size_zero, Nat.size_pow]

def encodeAction : Action → ℕ
  | none => 0
  | some (q,b,r) => Nat.pair (marker q) (if b then (if r then 1 else 2) else (if r then 3 else 4))

def encode : Table → ℕ
  | [] => 0
  | (u,v) :: l => Nat.pair (Nat.pair (encodeAction u) (encodeAction v)) (encode l)

def skip (m : ℕ) := m.unpair.2

def fetch (m : ℕ) (s : Bits) : ℕ := (skip^[s.length] m).unpair.1

theorem skip_le (i m : ℕ) : skip^[i] m ≤ m := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (Nat.unpair_right_le _).trans ih

theorem fetch_le (m : ℕ) (s : Bits) : fetch m s ≤ m :=
  (Nat.unpair_left_le _).trans (skip_le ..)

theorem fast_fetch : Fast (fun z : ℕ × Bits => fetch z.1 z.2) := by
  have s : Fast skip := Fast.snd.comp Fast.id.unpair
  have b : Fast (fun z : ℕ × Bits => skip^[z.2.length] z.1) := by
    apply Fast.iterate Fast.snd Fast.fst s arg
    rintro ⟨m, l⟩ i _
    have := Nat.size_le_size (skip_le i m)
    simp only [atSize, size_pair, size_nat]
    omega
  exact Fast.fst.comp b.unpair

/-- Missing rows halt. Columns correspond to reading zero and one. -/
def instruction (m : ℕ) (s : Bits) (b : Bool) : ℕ :=
  let a := (fetch m s).unpair
  if b then a.2 else a.1

def lookup : Table → ℕ → Row
  | [], _ => (none, none)
  | u :: _, 0 => u
  | _ :: l, n+1 => lookup l n

theorem fetch_encode (l : Table) (n : ℕ) :
    (skip^[n] (encode l)).unpair.1 =
      Nat.pair (encodeAction (lookup l n).1) (encodeAction (lookup l n).2) := by
  induction n generalizing l with
  | zero =>
    rcases l with _ | ⟨⟨u, v⟩, l⟩
    · rfl
    · simp [encode, lookup]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases l with _ | ⟨⟨u, v⟩, l⟩
    · exact ih []
    · simpa only [skip, encode, Nat.unpair_pair, lookup] using ih l

theorem instruction_encode (l : Table) (s : Bits) (b : Bool) :
    instruction (encode l) s b =
      encodeAction (if b then (lookup l s.length).2 else (lookup l s.length).1) := by
  cases b <;> simp [instruction, fetch, fetch_encode]

theorem instruction_le (m : ℕ) (s : Bits) (b : Bool) : instruction m s b ≤ m := by
  cases b
  · exact (Nat.unpair_left_le _).trans (fetch_le m s)
  · exact (Nat.unpair_right_le _).trans (fetch_le m s)

theorem fast_instruction : Fast (fun z : (ℕ × Bits) × Bool => instruction z.1.1 z.1.2 z.2) := by
  have a : Fast (fun z : (ℕ × Bits) × Bool => (fetch z.1.1 z.1.2).unpair) :=
    (fast_fetch.comp Fast.fst).unpair
  exact Fast.snd.choose (Fast.snd.comp a) (Fast.fst.comp a)

end Tape

end Rati.LogicalInduction.BitCost
