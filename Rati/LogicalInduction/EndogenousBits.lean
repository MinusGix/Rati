/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EndogenousReplay
import Rati.LogicalInduction.OpenFrontier

/-!
# Generating the evidence for self-quoting bits

Each bit has its own finite release date after publication. Dates can be
out of order and the delay can be unbounded. The answer may use *any*
earlier quote before release, including the quote for that bit itself.
Only the released bits constrain projections, computed by filtering the
powerset of the queried finite support.
-/

namespace Rati.LogicalInduction.Endogenous

open Existence Adaptive OpenFrontier

abbrev Prices := Market ℕ ℚ
abbrev Proposal := ℕ → Prices → ℕ → ℚ
abbrev World := ℕ → Bool

/-- Day of release. The quote for bit `i` is published on day `i`. -/
structure Delay where
  due : ℕ → ℕ
  later : ∀ i, i < due i

def tomorrow : Delay := ⟨Nat.succ, Nat.lt_succ_self⟩

/-- What will be announced by the scheduled date. -/
structure Bits where
  clock : Delay
  answer : Prices → World
  known : ∀ P Q i, (∀ d < clock.due i, P d = Q d) → answer P i = answer Q i

namespace Bits

variable (D : Bits) (P : Prices)

def stream : WorldStream World where
  atDay n := {w | ∀ i, D.clock.due i ≤ n → w i = D.answer P i}
  anti _ _ le _ hw i hi := hw i (hi.trans le)

@[simp] theorem initial : (D.stream P).atDay 0 = Set.univ := by
  ext w
  exact iff_true_intro (fun i hi => False.elim
    ((Nat.not_lt_zero i) ((D.clock.later i).trans_le hi)))

theorem survives (n : ℕ) : D.answer P ∈ (D.stream P).atDay n := fun _ _ => rfl

theorem unique_world : (D.stream P).limit = {D.answer P} := by
  ext w
  constructor
  · intro hw
    exact funext fun i => (D.stream P).limit_subset (D.clock.due i) hw i le_rfl
  · rintro (rfl : w = D.answer P)
    exact Set.mem_iInter.mpr (D.survives P)

/-- Any assignment to all unreleased bits remains possible. This includes
both answers for today's bit during the quote search. -/
theorem open_bits (n : ℕ) (a : World) :
    ∃ w ∈ (D.stream P).atDay n, ∀ i, n < D.clock.due i → w i = a i :=
  ⟨fun i => if D.clock.due i ≤ n then D.answer P i else a i,
    fun _ hi => ite_eq_left hi, fun _ hi => ite_eq_right hi.not_ge⟩

/-- Encode a finite subset of claims by its zero-extended indicator. -/
private def indicator : Finset ℕ ↪ (ℕ → ℚ) where
  toFun A i := if i ∈ A then 1 else 0
  inj' := by
    intro A B eq
    ext i
    have h := congrFun eq i
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all

private theorem indicator_apply (A : Finset ℕ) (i : ℕ) :
    indicator A i = if i ∈ A then 1 else 0 := rfl

/-- The constraints on one finite assignment. -/
def agrees (n : ℕ) (S A : Finset ℕ) : Prop :=
  ∀ i ∈ S, D.clock.due i ≤ n → decide (i ∈ A) = D.answer P i

instance (n : ℕ) (S A : Finset ℕ) : Decidable (D.agrees P n S A) := by
  unfold agrees
  infer_instance

def tables : FiniteProjectionStream (D.stream P) bitPayoff where
  proj n S := (S.powerset.filter (D.agrees P n S)).map indicator
  proj_sound n S _ hv := by
    obtain ⟨A, ha, rfl⟩ := Finset.mem_map.mp hv
    have ok := (Finset.mem_filter.mp ha).2
    refine ⟨fun i => if i ∈ S then decide (i ∈ A) else D.answer P i, ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      next h => exact ok i h hi
      next => rfl
    · intro i hi
      simp [bitPayoff, indicator_apply, hi]
  proj_complete n S w hw := by
    let A := S.filter fun i => w i
    refine ⟨indicator A, Finset.mem_map.mpr ⟨A, ?_, rfl⟩, ?_⟩
    · refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), fun i hi due => ?_⟩
      simp [A, hi, hw i due]
    · intro i hi
      simp [bitPayoff, indicator_apply, A, hi]

theorem tables_past (Q : Prices) (n : ℕ) (past : ∀ d < n, P d = Q d) (S : Finset ℕ) :
    (D.tables P).proj n S = (D.tables Q).proj n S := by
  apply congrArg (Finset.map indicator)
  apply Finset.filter_congr
  intro A _
  unfold agrees
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [D.known P Q i (fun d hd => past d (hd.trans_le hi))]

def feedback : Feedback bitPayoff where
  worlds := D.stream
  tables := D.tables
  unit _ w _ i := by unfold bitPayoff; split <;> norm_num
  past := D.tables_past

end Bits

end Rati.LogicalInduction.Endogenous
