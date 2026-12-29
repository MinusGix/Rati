/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Endogenous

/-!
# Executable diagonal prices and two kinds of convergence

Against a zero proposal the checked market corrects the third diagonal
quote. The answer flips from true to false because equality at the strict
threshold gives false. The second example has summable tracking errors
while the diagonal prices do not even form a Cauchy sequence.
-/

namespace Rati.LogicalInduction.Endogenous.Examples

open Adaptive Diagonal

def idle (_ : ℕ) : Policy ℕ where
  day _ _ := ⟨[]⟩
  causal i _ := Nat.zero_le i

def zeroProposal : Proposal := fun _ _ _ => 0

def half : Diagonal := constant tomorrow (1/2) (by norm_num)
def quotes : Prices := half.publish idle zeroProposal

def firstThree : Prices := (half.bits.feedback.archive (half.bank idle) zeroProposal 3).val

theorem same_projections (n : ℕ) (hn : n ≤ 3) (S : Finset ℕ) :
    (half.bits.tables firstThree).proj n S = (half.bits.tables quotes).proj n S :=
  half.bits.feedback.tables_run (half.bank idle) zeroProposal 3 n hn S

-- All three claims start free. Each release halves the joint possibilities.
#guard (List.range 4).map (fun n => ((half.bits.tables firstThree).proj n {0, 1, 2}).card) =
  [8, 4, 2, 1]
#guard (List.range 3).map (fun i => quotes i i) = [0, 0, 1/2]
#guard (List.range 3).map (half.bits.answer quotes) = [true, true, false]

example : ∃ B, ∀ N, (∑ i ∈ Finset.range N, |quotes i i - 1/2|) ≤ B :=
  constant_absolute idle zeroProposal tomorrow (1/2) (by norm_num) (by norm_num)

example (N : ℕ) :
    (((Finset.range (N+1)).filter fun i => 1/4 ≤ |quotes i i - 1/2|).card : ℚ) *
      (1/4)^2 < 24 :=
  (half.construct idle zeroProposal).next_count rfl N (by norm_num : (0 : ℚ) < 1/4)

/-- Select the threshold on the other side of one half from the previous
diagonal price. Allow arbitrarily many outstanding releases. -/
def swing : Diagonal where
  clock := ⟨fun n => 2*n+1, fun n => by omega⟩
  threshold
    | 0, _ => ⟨2/3, by norm_num⟩
    | n+1, h =>
      if h ⟨n, Nat.lt_succ_self n⟩ n < 1/2 then ⟨2/3, by norm_num⟩
      else ⟨1/3, by norm_num⟩

theorem many_open (k : ℕ) : ∀ i ∈ Finset.Icc k (2*k), 2*k < swing.clock.due i := by
  intro i hi
  have lo := (Finset.mem_Icc.mp hi).1
  change 2*k < 2*i+1
  omega

theorem next (P : Prices) (n : ℕ) :
    swing.level P (n+1) = if P n n < 1/2 then 2/3 else 1/3 := by
  simp only [level, swing]
  split <;> rfl

theorem interior (P : Prices) : swing.Interior P (1/3) := by
  intro i
  cases i with
  | zero => norm_num [level, swing]
  | succ n => rw [next]; split <;> norm_num

variable (base : ℕ → Policy ℕ) (propose : Proposal)

theorem summable_tracking :
    let P := swing.publish base propose
    Delay.FiniteVolume (fun i => P i i - swing.level P i) :=
  (swing.construct base propose).absolute _ (by norm_num) (interior _)

/-- Consecutive prices eventually stay at least 1/12 apart. The discrepancy
to the moving target still tends to zero. -/
theorem persistent_oscillation :
    let P := swing.publish base propose
    ∃ s, ∀ n ≥ s, 1/12 < |P (n+1) (n+1) - P n n| := by
  let P := swing.publish base propose
  obtain ⟨s, hs⟩ := (swing.construct base propose).tracking (1/12) (by norm_num)
  refine ⟨s, fun n hn => ?_⟩
  have near := abs_lt.mp (hs (n+1) (Nat.le_succ_of_le hn))
  rw [next] at near
  change 1/12 < |P (n+1) (n+1) - P n n|
  unfold P
  split at near
  · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

end Rati.LogicalInduction.Endogenous.Examples
