/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesBlackwell
import Rati.Condensation.ParityInteractiveCopiesPenalty
import Rati.Condensation.ParityInteractiveCopiesSelection

/-!
# Coordinates for opposite openings
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

/-- Both the hidden state and a two-bit answer have four possibilities.
State zero in each coordinate means agreement with the target mark. -/
abbrev Quad := Bool × Bool

def four {α : Type*} (a b c d : α) : Quad → α
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

theorem sum_four (f : Quad → ℝ) :
    ∑ i, f i = f (false,false) + f (false,true) + f (true,false) + f (true,true) := by
  simp [Fintype.sum_prod_type]
  ring

def face (b u : Bool) := if u then !b else b

/-- The target marks b, and o records whether the speakers swap places. -/
def state (b o : Bool) (x : Quad) :=
  if o then (face b x.2,face b x.1) else (face b x.1,face b x.2)

theorem involution : ∀ (b o : Bool) (x : Quad), state b o (state b o x) = x := by decide

theorem sum_states (b o : Bool) (f : Quad → ℝ) : ∑ x, f x = ∑ x, f (state b o x) :=
  (Equiv.sum_comp (Equiv.ofBijective (state b o)
    (Function.Involutive.bijective (involution b o))) f).symm

def compress (s : Bool × Bool × Bool) : Quad := (s.1,s.2.1)
def short (r : Bool) (a : Plan) := compress ∘ Plan.say r a

def privateWorld (x y : Quad) : World Bool Bool := ((x.1,y.1),(x.2,y.2))

/-- Sum out the private faces in the order seen by the target. -/
theorem four_faces {S : Type} [Fintype S] [DecidableEq S] (μ : Law Bool)
    (f : World Bool Bool → S) (x : Quad) (r o : Bool) (s : S) :
    let q := μ.p r
    let c (u : Quad) := if f (privateWorld x (state r o u)) = s then (1 : ℝ) else 0
    Dialogue.signal μ μ f x s = q*q*c (false,false) + q*(1-q)*c (false,true) +
      (1-q)*q*c (true,false) + (1-q)*(1-q)*c (true,true) := by
  rw [signal_apply,Law.mass,sum_states r o,sum_four]
  have a (v : Bool) : μ.p (face r v) = if v then 1-μ.p r else μ.p r := by
    cases v <;> simp [face,other_prob]
  cases o <;> simp only [Law.prod_apply,privateWorld,state,Bool.false_eq_true,↓reduceIte,a]
    <;> simp [mul_comm,face]

/-- Drop a redundant final answer coordinate. -/
theorem shorten (μ : Law Bool) (r : Bool) (a : Plan) :
    (Dialogue.signal μ μ (Plan.say r a)).BlackwellDominates (Dialogue.signal μ μ (short r a)) :=
  signal_refine μ μ (fun _ _ h => congrArg compress h)

theorem expand (μ : Law Bool) (r : Bool) (a : Plan) (h : a.2.2 ≠ .split) :
    (Dialogue.signal μ μ (short r a)).BlackwellDominates (Dialogue.signal μ μ (Plan.say r a)) := by
  have e : ∀ (r : Bool) (a : Plan), a.2.2 ≠ .split → ∀ w, (Plan.say r a w).2.2 = false := by
    decide +kernel
  refine signal_refine μ μ (fun w z t => ?_)
  have u := congrArg Prod.fst t
  have v := congrArg Prod.snd t
  exact Prod.ext u (Prod.ext v ((e r a h w).trans (e r a h z).symm))

def flag (m : Mode) (y v : Bool) :=
  match m with
  | .both => !y && !v
  | .bit | .split => y
  | .heavy => y && v
  | .rare => y && !v
  | _ => false

def code (m : Mode) (x u : Quad) : Quad :=
  if !x.1 && !u.1 then (true,flag m x.2 u.2) else (false,!x.2 && !u.2)

theorem short_code : ∀ (b r o : Bool) (m : Mode), m ≠ .full → ∀ (x u : Quad),
    short r (b,o,m) (privateWorld (state b o x) (state r o u)) = code m x u := by
  decide +kernel

/-- The only two numbers that vary on a first hit are the
probabilities of a second mark on agreement and disagreement. -/
def agree (q : ℝ) (m : Mode) := if m = .both then q else 0

def differ (q : ℝ) : Mode → ℝ
  | .bit | .split => 1
  | .heavy => 1-q
  | .rare => q
  | _ => 0

def table (q u v : ℝ) : Quad → Quad → ℝ :=
  let t := 1-q
  four (four (t*t) (t*q) (q*(1-u)) (q*u))
    (four t 0 (q*(1-v)) (q*v)) (four t q 0 0) (four 1 0 0 0)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
