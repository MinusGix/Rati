/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitEncoding
public import Mathlib.Data.Nat.Pairing

/-!
# A clocked language for uniform strategies

Programs are finite. There is no instruction taking an arbitrary
function as a parameter. The loop clock is a list, with one transition
per element. A loop can still produce enormous states. Every transition
pays for both its input and its result.

This is an explicit cost model. The power six is a conservative tariff
for the elementary binary operations, including rational reduction.
Nothing depends on that particular degree.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

namespace Cell

def first : Cell → Cell
  | .pair x _ => x
  | _ => .nil

def second : Cell → Cell
  | .pair _ y => y
  | _ => .nil

def flag : Cell → Bool
  | .bit b => b
  | _ => false

def index : Cell → ℕ
  | .nat n => n
  | _ => 0

def number : Cell → ℚ
  | .rat q => q
  | _ => 0

end Cell

/-- A fixed instruction set. Range is taken over the positions of a
supplied list. A lone binary integer never authorizes that much work. -/
inductive Op where
  | input | literal (v : Cell) | first | second | choose
  | add | mul | inv | le | eqNat | less | asRat | unpair | blanks
  | length | range | take | append | readBit | tail | flatten
  | sum | prod
  deriving Countable

def Op.eval (o : Op) (x : Cell) : Cell :=
  match o with
  | input => x
  | literal v => v
  | first => x.first
  | second => x.second
  | choose => if x.first.flag then x.second.first else x.second.second
  | add => .rat (x.first.number + x.second.number)
  | mul => .rat (x.first.number * x.second.number)
  | inv => .rat x.number⁻¹
  | le => .bit (decide (x.first.number ≤ x.second.number))
  | eqNat => .bit (decide (x.first.index = x.second.index))
  | less => .bit (decide (x.first.index < x.second.index))
  | asRat => .rat x.index
  | unpair => pack x.index.unpair
  | blanks => pack (List.replicate x.index.size false)
  | length => .nat x.items.length
  | range => .list ((List.range x.items.length).map Cell.nat)
  | take => .list (x.first.items.take x.second.index)
  | append => .list (x.first.items ++ x.second.items)
  | readBit => .bit ((x.first.items[x.second.index]?.getD .nil).flag)
  | tail => .list x.items.tail
  | flatten => .list (x.items.flatMap Cell.items)
  | sum => .rat (x.items.map Cell.number).sum
  | prod => .rat (x.items.map Cell.number).prod

inductive Code where
  | basic (o : Op)
  | seq (f g : Code)
  | pair (f g : Code)
  | each (body : Code)
  | loop (step : Code)
  deriving Countable

def tariff (i o : ℕ) : ℕ := i + o + (i + o + 1)^6

def bill (x y : Cell) (t : ℕ) : Cell × ℕ :=
  (y, t + tariff x.bits y.bits)

/-- Charge the sum over all visited states, including intermediate ones. -/
def repeatStep (f : Cell → Cell × ℕ) (x : Cell) : ℕ → Cell × ℕ
  | 0 => (x, 0)
  | n+1 =>
    let a := repeatStep f x n
    let b := f a.1
    (b.1, a.2 + b.2)

/-- The program returns both its answer and its charge. A map retains
the shared input in the first component, so a subroutine must pay to
read it at each call. -/
def Code.exec : Code → Cell → Cell × ℕ
  | .basic o, x => bill x (o.eval x) 0
  | .seq f g, x =>
    let a := f.exec x
    let b := g.exec a.1
    bill x b.1 (a.2 + b.2)
  | .pair f g, x =>
    let a := f.exec x
    let b := g.exec x
    bill x (.pair a.1 b.1) (a.2 + b.2)
  | .each f, x =>
    let ys := x.second.items.map (fun a => f.exec (.pair x.first a))
    bill x (.list (ys.map Prod.fst)) (ys.map Prod.snd).sum
  | .loop f, x =>
    let a := repeatStep f.exec x.second x.first.items.length
    bill x a.1 a.2

theorem Code.charge (e : Code) (x : Cell) :
    x.bits + (e.exec x).1.bits ≤ (e.exec x).2 := by
  cases e <;> simp only [exec, bill, tariff] <;> omega

variable {α β : Type} [Packed α] [Packed β]

/-- All inputs, including histories never reached by the market, use
one fixed program and one fixed polynomial clock. -/
structure Runs (e : Code) (p : Clock) (f : α → β) : Prop where
  out : ∀ x, (e.exec (pack x)).1 = pack (f x)
  time : ∀ x : α, (e.exec (pack x)).2 ≤ p.atSize (size x)

def Fast (f : α → β) : Prop := ∃ e p, Runs e p f

theorem Runs.size_le {e : Code} {p : Clock} {f : α → β} (h : Runs e p f) (x : α) :
    size (f x) ≤ p.atSize (size x) := by
  have a := (e.charge (pack x)).trans (h.time x)
  rw [h.out] at a
  exact (Nat.le_add_left ..).trans a

theorem Fast.size_bound {f : α → β} (h : Fast f) :
    ∃ p : Clock, ∀ x, size (f x) ≤ p.atSize (size x) :=
  let ⟨_, p, hp⟩ := h
  ⟨p, hp.size_le⟩

/-- Countability comes from finite programs, independently of the clock. -/
instance fastCountable : Countable {f : α → β // Fast f} := by
  classical
  let prog (f : {f : α → β // Fast f}) := Classical.choose f.prop
  apply Function.Injective.countable (f := prog)
  intro f g e
  obtain ⟨p, hp⟩ : ∃ p, Runs (prog f) p f.val := Classical.choose_spec f.prop
  obtain ⟨q, hq⟩ : ∃ q, Runs (prog g) q g.val := Classical.choose_spec g.prop
  rw [e] at hp
  exact Subtype.ext (funext fun x => Packed.inj ((hp.out x).symm.trans (hq.out x)))

end Rati.LogicalInduction.BitCost
