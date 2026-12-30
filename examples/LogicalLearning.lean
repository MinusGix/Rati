/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ConceptTraining
import Rati.LogicalInduction.CertifiedTraining

/-!
# One label, infinitely many expressions

Claims 3k report the hidden bit, claims 3k+1 its complement, and 3k+2
always pay 1/2. Day one reveals the bit. Only claim zero is used for
training. Run with `lake env lean examples/LogicalLearning.lean`.
-/

namespace LogicalLearningExamples

open Rati.LogicalInduction Rati.LogicalInduction.UnconditionalSuite
open Rati.LogicalInduction.MovingClaims Rati.LogicalInduction.CertifiedTraining
open Rati.Bridge.ConceptTraining

def value (w : Bool) (x : ℕ) : ℚ :=
  if x % 3 = 0 then (if w then 1 else 0)
  else if x % 3 = 1 then (if w then 0 else 1) else 1/2

def D : Evidence Bool ℕ Unit where
  eval := value
  unit w x := by unfold value; split_ifs <;> norm_num
  accepts _ w := w = true
  release n := {_r : Unit | n = 1}

def table := Proposer.finiteTable D.stream D.eval (dec := fun n w =>
  decidable_of_iff (n = 0 ∨ w = true) (by
    constructor
    · rintro (rfl | rfl) r ⟨d, hd, hr⟩
      · change d = 1 at hr
        omega
      · rfl
    · intro h
      by_cases hn : n = 0
      · exact Or.inl hn
      exact Or.inr (h () ⟨1, by omega, rfl⟩)))

def pool : CountableSection4Pool ℕ where
  preemptSeqs i n := i + n
  persistSeqs i := (fun n => i + n, fun _ => 1/2)
  selfTrustSeqs i := ⟨fun _ => i, fun _ => i, Nat.succ, Nat.succ, Nat.lt_succ_self⟩
  kellySeqs i := ⟨fun n => i + n, id, strictMono_id⟩

/-- Audit a different pair each day. Their prices must sum to at most one. -/
def audit (i n : ℕ) : Test ℕ :=
  ⟨[(3 * (i + n), 1), (3 * (i + n) + 1, 1)], 1, 1, zero_le_one⟩

theorem certified (i n : ℕ) : Nonempty (D.Certificate n (audit i n)) := by
  refine ⟨Evidence.law (fun w => ?_)⟩
  cases w <;> norm_num [D, value, audit, Test.quote, Nat.add_mod]

def model := blend (value false) (value true)
def labels (_ : ℕ) := anchor (0 : ℕ) 1
def raw := model.prices neutral labels
def published := learned D pool audit table model neutral labels

theorem checked : Guarantees D pool audit published :=
  learned_guarantees D pool audit table model neutral labels (w := true) (fun _ _ _ => rfl)

theorem bounded (i : ℕ) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1), (audit i n).loss (published n) ≤ C :=
  checked.loss i (certified i)

-- Neither held-out claim appeared in the training test.
#guard raw 0 301 = 1/2
#guard raw 1 301 = 0
#guard raw 1 302 = 1/2
#guard published 0 301 = 1/2
#guard published 1 300 = 1
#guard published 1 301 = 0
#guard published 1 302 = 1/2
#eval (List.range 2).map fun day => [300, 301, 302].map (published day)

end LogicalLearningExamples
