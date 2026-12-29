/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# Buying a reusable proof plan on demand

A node is one observable request history. Gross is the signed improvement
over direct search at this request, including use costs. Setup is charged
once on first use. Both numbers are totals over all blocks with this prefix,
using the same weights everywhere. Child histories partition the continuing
blocks independently of the decision. Some blocks may end here.

The backward pass uses the whole table. Its output makes decisions from the
observable history and ownership alone. This gives an optimum on the given
table, with no inference about the distribution of new blocks.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionOption

variable {S : Type}

structure Request (S : Type) where
  signal : S
  gross : ℚ
  setup : ℚ

/-- Future values when the plan is already owned or still available to buy. -/
structure Values where
  owned : ℚ
  waiting : ℚ
  deriving Repr

def Values.get (v : Values) (paid : Bool) := if paid then v.owned else v.waiting

def Values.premium (v : Values) := v.owned - v.waiting

def Values.add (v w : Values) : Values := ⟨v.owned + w.owned, v.waiting + w.waiting⟩

theorem Values.premium_add (v w : Values) :
    (v.add w).premium = v.premium + w.premium := by
  unfold add premium
  dsimp only
  linarith

namespace Request

variable (r : Request S) (v : Values)

/-- Payoff of one action with continuation values v. Skipping leaves
ownership unchanged. Firing buys if necessary and retains ownership. -/
def branch (paid fire : Bool) :=
  (if fire then r.gross - (if paid then 0 else r.setup) else 0) + v.get (paid || fire)

def step : Values :=
  ⟨v.owned + max r.gross 0, max v.waiting (r.gross - r.setup + v.owned)⟩

/-- Strict comparison breaks ties in favor of direct search. -/
def prefer (paid : Bool) :=
  if paid then decide (0 < r.gross) else decide (0 < r.gross + v.premium - r.setup)

theorem buy_iff :
    r.prefer v false = true ↔ r.setup < r.gross + v.premium := by
  simp [prefer, sub_pos]

theorem prefer_iff (paid : Bool) :
    r.prefer v paid = true ↔ r.branch v paid false < r.branch v paid true := by
  cases paid
  · rw [buy_iff]
    change _ ↔ 0 + v.waiting < r.gross - r.setup + v.owned
    unfold Values.premium
    constructor <;> intro <;> linarith
  · simp [prefer, branch, Values.get]

theorem step_eq (paid : Bool) :
    (r.step v).get paid = max (r.branch v paid false) (r.branch v paid true) := by
  cases paid <;> simp [step, branch, Values.get, max_def]
  split_ifs <;> linarith

theorem prefer_attains (paid : Bool) :
    r.branch v paid (r.prefer v paid) = (r.step v).get paid := by
  rw [step_eq]
  by_cases h : r.prefer v paid = true
  · rw [h, max_eq_right ((r.prefer_iff v paid).mp h).le]
  · rw [Bool.eq_false_iff.mpr h, max_eq_left (not_lt.mp (mt (r.prefer_iff v paid).mpr h))]

theorem branch_le (paid fire : Bool) :
    r.branch v paid fire ≤ (r.step v).get paid := by
  rw [step_eq]
  cases fire
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Sharp local condition for the capped formula. With a negative gross,
a continuation premium larger than today's fee would make ownership worth
more than that fee, since buying requires using the plan. -/
theorem capped_iff :
    (r.step v).premium = min r.setup (max r.gross 0 + v.premium) ↔
      0 ≤ r.gross ∨ v.premium ≤ r.setup := by
  rcases le_or_gt 0 r.gross with gain | loss
  · rw [iff_true_intro (Or.inl gain), iff_true]
    simp only [Values.premium, step, max_eq_left gain, max_def, min_def]
    split_ifs <;> linarith
  · rw [or_iff_right loss.not_ge]
    unfold Values.premium step
    simp only [max_eq_right loss.le, add_zero, zero_add, max_def, min_def]
    split_ifs <;> constructor <;> intro <;> linarith

end Request

/-- A forest in first-child, next-sibling form. Siblings are disjoint
alternatives. The same signal may occur at different histories. -/
inductive Forest (S : Type)
  | nil
  | cons (here : Request S) (children siblings : Forest S)

namespace Forest

/-- At each observed node, choose a Boolean action and continuation plan
given the inherited ownership state. Siblings inherit that same original
state, since the current request does not occur on their histories. -/
def Plan : Forest S → Type
  | nil => Unit
  | cons _ f g => (Bool → Bool × f.Plan) × g.Plan

def run : (t : Forest S) → t.Plan → Bool → ℚ
  | nil, _, _ => 0
  | cons r f g, a, paid =>
    let (fire, later) := a.1 paid
    (if fire then r.gross - (if paid then 0 else r.setup) else 0) +
      f.run later (paid || fire) + g.run a.2 paid

/-- Compute both values and an attaining plan together, sharing the
continuation between the two possible ownership states. -/
def solve : (t : Forest S) → Values × t.Plan
  | nil => (⟨0, 0⟩, ())
  | cons r f g =>
    let (v, a) := f.solve
    let (w, b) := g.solve
    ((r.step v).add w, (fun paid => (r.prefer v paid, a), b))

def value (t : Forest S) := t.solve.1
def best (t : Forest S) := t.solve.2

@[simp] theorem value_cons (r : Request S) (f g : Forest S) :
    (cons r f g).value = (r.step f.value).add g.value := rfl

theorem attains (t : Forest S) (paid : Bool) :
    t.run t.best paid = t.value.get paid := by
  induction t generalizing paid with
  | nil => cases paid <;> rfl
  | cons r f g ih jh =>
    change _ + f.run f.best (paid || r.prefer f.value paid) + g.run g.best paid = _
    rw [ih, jh, value_cons]
    change r.branch f.value paid (r.prefer f.value paid) + g.value.get paid = _
    rw [Request.prefer_attains]
    cases paid <;> rfl

theorem optimal (t : Forest S) (a : t.Plan) (paid : Bool) :
    t.run a paid ≤ t.value.get paid := by
  induction t generalizing paid with
  | nil => cases paid <;> exact le_rfl
  | cons r f g ih jh =>
    change _ + f.run (a.1 paid).2 (paid || (a.1 paid).1) + g.run a.2 paid ≤ _
    refine le_trans (add_le_add (add_le_add le_rfl (ih _ _)) (jh _ _)) ?_
    change r.branch f.value paid (a.1 paid).1 + g.value.get paid ≤ _
    rw [value_cons]
    refine (add_le_add (r.branch_le f.value paid _) le_rfl).trans ?_
    cases paid <;> exact le_rfl

theorem run_le_best (t : Forest S) (a : t.Plan) (paid : Bool) :
    t.run a paid ≤ t.run t.best paid := (t.optimal a paid).trans_eq (t.attains paid).symm

/-- Total setup over the blocks entering this forest, without counting
the same blocks again in their later requests. -/
def fees : Forest S → ℚ
  | nil => 0
  | cons r _ g => r.setup + g.fees

/-- The blocks that continue have no more total setup than those present.
At a leaf the condition is precisely nonnegative setup. -/
def Consistent : Forest S → Prop
  | nil => True
  | cons r f g => f.fees ≤ r.setup ∧ f.Consistent ∧ g.Consistent

def checkFees : Forest S → Bool
  | nil => true
  | cons r f g => decide (f.fees ≤ r.setup) && f.checkFees && g.checkFees

theorem checkFees_iff (t : Forest S) : t.checkFees = true ↔ t.Consistent := by
  induction t with
  | nil => simp [checkFees, Consistent]
  | cons _ _ _ ih jh => simp [checkFees, Consistent, ih, jh, and_assoc]

theorem premium_bounds (t : Forest S) (h : t.Consistent) :
    0 ≤ t.value.premium ∧ t.value.premium ≤ t.fees := by
  induction t with
  | nil =>
    change 0 ≤ (0 : ℚ) - 0 ∧ (0 : ℚ) - 0 ≤ 0
    simp
  | cons r f g ih jh =>
    obtain ⟨lo, hi⟩ := ih h.2.1
    obtain ⟨gl, gu⟩ := jh h.2.2
    have cap := hi.trans h.1
    rw [value_cons, Values.premium_add, (r.capped_iff f.value).mpr (Or.inr cap), fees]
    exact ⟨add_nonneg (le_min (lo.trans cap) (add_nonneg (le_max_right _ _) lo)) gl,
      add_le_add (min_le_left _ _) gu⟩

/-- When using the plan is optional, the value of already owning it is
positive gross plus the future premium, capped by today's fee. -/
theorem node_premium (r : Request S) (f : Forest S)
    (h : f.Consistent) (fees : f.fees ≤ r.setup) :
    (r.step f.value).premium = min r.setup (max r.gross 0 + f.value.premium) :=
  (r.capped_iff f.value).mpr (Or.inr ((f.premium_bounds h).2.trans fees))

theorem buy_iff (r : Request S) (f g : Forest S) :
    ((cons r f g).best.1 false).1 = true ↔ r.setup < r.gross + f.value.premium :=
  r.buy_iff f.value

theorem reuse_iff (r : Request S) (f g : Forest S) :
    ((cons r f g).best.1 true).1 = true ↔ 0 < r.gross := by
  change r.prefer f.value true = true ↔ _
  simp [Request.prefer]

/-- Future savings can justify buying below the standalone threshold,
but never justify a first use with nonpositive gross on a consistent tree. -/
theorem positive_of_buy (r : Request S) (f g : Forest S) (h : (cons r f g).Consistent)
    (buy : ((cons r f g).best.1 false).1 = true) : 0 < r.gross := by
  have cap := (f.premium_bounds h.2.1).2.trans h.1
  linarith [(buy_iff r f g).mp buy]

/-- Compile a rule at each node for comparison with the backward pass. -/
def rule (act : Request S → Bool → Bool) : (t : Forest S) → t.Plan
  | nil => ()
  | cons r f g => (fun paid => (act r paid, rule act f), rule act g)

def myopic (t : Forest S) : t.Plan := rule (fun r => r.prefer ⟨0, 0⟩) t

def trigger (t : Forest S) (fire : S → Bool) : t.Plan := rule (fun r _ => fire r.signal) t

end Forest

end Rati.Bridge.AcquisitionOption
