/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitControl

/-!
# Uniform execution of binary tape machines

The head scans the first bit of the right stack. Both stacks have
implicit tails of blank zeroes. Each transition writes one bit, moves
left or right and enters a new state. After halting the configuration
is unchanged. No bound on the number of states is fixed in advance.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

namespace Tape

abbrev Config := Bits × Bits × Bits

def scan (r : Bits) : Bool := r[0]?.getD false

def move (q : Bits) (write right : Bool) (c : Config) : Config :=
  if right then (q, write :: c.2.1, c.2.2.tail)
  else (q, c.2.1.tail, scan c.2.1 :: write :: c.2.2.tail)

def perform (a : Action) (c : Config) : Config :=
  match a with
  | none => c
  | some (s,b,r) => move (List.replicate s false) b r c

/-- Direct semantics of any finite table. -/
def step (l : Table) (c : Config) : Config :=
  let row := lookup l c.1.length
  perform (if scan c.2.2 then row.2 else row.1) c

def rightward (tag : ℕ) := if tag = 1 then true else decide (tag = 3)

def execute (a : ℕ) (c : Config) : Config :=
  let tag := a.unpair.2
  if tag = 0 then c
  else move (blanks a.unpair.1) (decide (tag < 3)) (rightward tag) c

theorem execute_action (a : Action) (c : Config) : execute (encodeAction a) c = perform a c := by
  rcases a with _|⟨q,b,r⟩
  · rfl
  cases b <;> cases r <;> simp [execute, encodeAction, perform, blanks, rightward]

def advance (m : ℕ) (c : Config) : Config := execute (instruction m c.1 (scan c.2.2)) c

theorem advance_encode (l : Table) : advance (encode l) = step l := by
  funext c
  rw [advance, instruction_encode, execute_action]
  rfl

theorem fast_scan : Fast scan := Fast.id.readBit (Fast.const 0)

variable {α : Type} [Packed α]

theorem fast_move {q : α → Bits} {b r : α → Bool} {c : α → Config}
    (hq : Fast q) (hb : Fast b) (hr : Fast r) (hc : Fast c) :
    Fast (fun x => move (q x) (b x) (r x) (c x)) := by
  have l := Fast.fst.comp (Fast.snd.comp hc)
  have t := (Fast.snd.comp (Fast.snd.comp hc)).tail
  exact hr.choose (hq.pair ((hb.cons l).pair t))
    (hq.pair (l.tail.pair ((fast_scan.comp l).cons (hb.cons t))))

theorem fast_execute : Fast (fun z : ℕ × Config => execute z.1 z.2) := by
  have a : Fast (fun z : ℕ × Config => z.1.unpair) := Fast.fst.unpair
  have t := Fast.snd.comp a
  have r : Fast rightward := Fast.ite (P := fun i : ℕ => i = 1)
    (Fast.id.eqNat (Fast.const 1)) (Fast.const true) (Fast.id.eqNat (Fast.const 3))
  exact Fast.ite (P := fun z : ℕ × Config => z.1.unpair.2 = 0)
    (t.eqNat (Fast.const 0)) Fast.snd (fast_move (fast_blanks.comp (Fast.fst.comp a))
      (t.less (Fast.const 3)) (r.comp t) Fast.snd)

theorem fast_advance : Fast (fun z : ℕ × Config => advance z.1 z.2) := by
  have state : Fast (fun z : ℕ × Config => z.2.1) := Fast.fst.comp Fast.snd
  have head : Fast (fun z : ℕ × Config => scan z.2.2.2) :=
    fast_scan.comp (Fast.snd.comp (Fast.snd.comp Fast.snd))
  exact fast_execute.comp ((fast_instruction.comp ((Fast.fst.pair state).pair head)).pair Fast.snd)

@[simp] theorem config_size (c : Config) :
    size c = 2 * (c.1.length + c.2.1.length + c.2.2.length) + 5 := by
  rcases c with ⟨s,l,r⟩
  simp only [size_pair, size_word]
  omega

theorem move_le (q : Bits) (b r : Bool) (c : Config) :
    size (move q b r c) ≤ size c + 2 * q.length + 4 := by
  cases r <;> simp only [move, Bool.false_eq_true, ↓reduceIte, config_size, List.length_cons,
    List.length_tail] <;> omega

theorem advance_le (m : ℕ) (c : Config) :
    size (advance m c) ≤ size c + (2 * m.size + 4) := by
  have a := Nat.size_le_size ((Nat.unpair_left_le _).trans (instruction_le m c.1 (scan c.2.2)))
  simp only [advance, execute]
  split
  · omega
  · apply (move_le ..).trans
    simp only [blanks, List.length_replicate]
    omega

theorem space (m : ℕ) (c : Config) (i : ℕ) :
    size ((advance m)^[i] c) ≤ size c + i * (2 * m.size + 4) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    exact (advance_le m _).trans (by omega)

/-- True followed by the input bit, with a blank to end the input.
Trailing zeros in a history remain observable on the tape. -/
def frame (w : Bits) : Bits := w.flatMap fun b => [true, b]

def start (w : Bits) : Config := ([],[],frame w)

theorem fast_start : Fast start := by
  have h : Fast frame :=
    Fast.id.flatMap (f := fun z : Bits × Bool => [true,z.2])
      ((Fast.const true).cons Fast.snd.single)
  exact (Fast.const []).pair ((Fast.const []).pair h)

end Tape

end Rati.LogicalInduction.BitCost
