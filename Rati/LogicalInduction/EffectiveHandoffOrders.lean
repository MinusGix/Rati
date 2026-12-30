/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffGame

/-!
# Three roles, countably many policies

One reader of the reference price has the given calendar, another
reader of the current price never trades ahead. Every other reader
uses the reference price but trades only in a single stage and has
a fixed personal horizon. No current selection uses more than one bit.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}

inductive Person | lead | current | helper (k : ℕ) deriving DecidableEq

namespace Person

def role : Person → Role
  | .lead => .left
  | .current => .right
  | .helper _ => .aux

def side (p : Person) : Bool := decide (p.role = .right)

def works (k : ℕ) (p : Person) : Prop := p = .helper k ∨ p = .lead ∨ p = .current

instance (p : Person) (k : ℕ) : Decidable (works k p) := by unfold works; infer_instance

def calendar (h : ℕ → ℕ) (p : Person) (n : ℕ) := match p with
  | .lead => h n
  | .current => n
  | .helper k => n + length k

end Person

namespace Block

variable (q : Block h)

def copy (s : Role) (i : ℕ) := if s = .right then q.date i else q.target

def split (k i : ℕ) (s : Role) (v : Feature) : Feature :=
  match s with
  | .right => v
  | .left => if i = 0 then .max (.const 0) v else
      if i = middle k + 1 then .min (.const 0) v else .const 0
  | .aux => if i = 0 then .min (.const 0) v else
      if i = middle k + 1 then .max (.const 0) v else v

private theorem split_rank {v : Feature} (hv : v.rank ≤ n) (k i : ℕ) (s : Role) :
    (split k i s v).rank ≤ n := by
  cases s <;> unfold split <;> split_ifs <;>
    simp [ExpressibleFeature.rank_min, ExpressibleFeature.rank, hv]

theorem split_eval (p : Person) (P : Prices) (i : ℕ) :
    (split q.stage i p.role (q.orderAt i p.side (q.observe P i p.side))).eval P =
      (q.tape P).part q.stage i p.role := by
  cases p <;> simp only [Person.side, Person.role, split, Tape.part, assign, tape] <;>
    (first | rfl | split_ifs <;> simp [ExpressibleFeature.eval_min, ExpressibleFeature.eval])

/-- The lead account only ever orders on the first and final days. -/
def boundary (i : ℕ) (p : Person) : Prop :=
  p ≠ .lead ∨ i = 0 ∨ i = middle q.stage + 1

instance (q : Block h) (i : ℕ) (p : Person) : Decidable (q.boundary i p) := by
  unfold boundary
  infer_instance

noncomputable def post (p : Person) (i : ℕ) (z : Bool) : DayStrategy Claim ℚ :=
  if p.works q.stage ∧ q.boundary i p then
    let base := split q.stage i p.role (q.orderAt i p.side z)
    let qty := ExpressibleFeature.mul (.const (q.money.scale p.role * mult q.stage i p.role)) base
    ⟨[(some (q.copy p.role i), qty), (none, .neg qty)]⟩
  else ⟨[]⟩

theorem post_rank (p : Person) (i : ℕ) (z : Bool) : (q.post p i z).rank ≤ q.date i := by
  unfold post
  split
  · have le := split_rank (q.rank i p.side z) q.stage i p.role
    simp [DayStrategy.rank, ExpressibleFeature.rank, le]
  exact Nat.zero_le _

theorem post_listed (today : ∀ n, n ≤ h n) (hi : i < length q.stage) (p : Person)
    (z : Bool) (mem : some j ∈ (q.post p i z).tradedClaims) :
    j ≤ p.calendar h (q.date i) := by
  unfold post at mem
  split at mem
  next on =>
    have eq : j = q.copy p.role i := by simpa [DayStrategy.tradedClaims] using mem
    rw [eq]
    cases p with
    | lead =>
      have active := on.2
      simp only [boundary, ne_eq, not_true_eq_false, false_or] at active
      rcases active with rfl | rfl
      · simpa [copy, Person.role, Person.calendar, date] using q.listed
      exact today q.target
    | current => exact le_rfl
    | helper k =>
      have same : k = q.stage := by simpa [Person.works] using on.1
      subst k
      change q.target ≤ q.date i + length q.stage
      unfold target date length
      omega
  simp [DayStrategy.tradedClaims] at mem

end Block

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
