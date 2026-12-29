/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfilePrices
import Rati.LogicalInduction.CompactProfileDiagonal

/-!
# Exact expressive power of funded traders

A trader with a lower bound realizes every countable union of closed
sets. Countably many such traders realize every countable intersection
of such unions. Dropping the lower bounds does not enlarge the second
class. Only one current price test on one fresh claim is needed.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {P Q : Path} {f : Bits → Bits}

def run (f : Bits → Bits) (P : Path) := Pulse.trade (f (tape P)) P

theorem Past.agree (past : Past f) (eq : ∀ i ≤ n, P i i = Q i i) :
    run f P n = run f Q n :=
  Pulse.congr (fun _ lo => past fun j lt => congrArg bit (eq j (lt.le.trans lo))) eq

theorem Past.causal (past : Past f) : IsCausal (run f) :=
  fun _ _ _ earlier => past.agree fun _ le => congrFun (earlier _ le) _

theorem Past.locality (past : Past f) : Local (run f) := by
  intro n x
  refine ⟨(range (n+1)).image (fun j => (j, j)), fun y eq => ?_⟩
  exact past.agree (P := Function.curry x) (Q := Function.curry y) fun j le =>
    eq _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le le)))

theorem run_funded (f : Bits → Bits) : Funded (run f) := fun _ => Pulse.floor _ _

theorem run_safe (f : Bits → Bits) (P : Path) :
    ¬ ExploitsStream bits bitPayoff P (run f P) ↔ Quiet (f (tape P)) :=
  (Pulse.wins _ _).not.trans quiet_iff.symm

theorem FSigma.trader (h : FSigma S) :
    ∃ t, IsCausal t ∧ Local t ∧ Funded t ∧ Outcome t S := by
  obtain ⟨f, early, ok⟩ := h.schedule
  exact ⟨run f, early.causal, early.locality, run_funded f,
    fun P => (run_safe f P).trans (ok _).symm⟩

theorem funded_iff : FSigma S ↔ ∃ t, IsCausal t ∧ Local t ∧ Funded t ∧ Outcome t S :=
  ⟨FSigma.trader, fun ⟨_, _, read, floor, ok⟩ => ok.fsigma read floor⟩

theorem PiThree.family (h : PiThree S) :
    ∃ T : ℕ → Strategy, (∀ i, IsCausal (T i)) ∧ LocalOrders T ∧
      (∀ i, Funded (T i)) ∧ Joint T S := by
  obtain ⟨A, nice, eq⟩ := h
  choose T causal read low ok using fun i => (nice i).trader
  refine ⟨T, causal, read, low, fun P => ?_⟩
  rw [protects_iff, eq]
  exact forall_congr' fun i => ok i P

theorem countable_iff : PiThree S ↔ ∃ T : ℕ → Strategy, LocalOrders T ∧ Joint T S := by
  constructor
  · intro h
    obtain ⟨T, _, read, _, ok⟩ := h.family
    exact ⟨T, read, ok⟩
  rintro ⟨_, read, ok⟩
  exact ok.piThree read

/-- The same safe histories cannot be obtained by *any* finite team
with finite reads, even allowing arbitrary risk and future access. -/
theorem strict :
    (∃ T : ℕ → Strategy, (∀ i, IsCausal (T i)) ∧ LocalOrders T ∧
      (∀ i, Funded (T i)) ∧ Joint T diagonal) ∧
    ∀ {I : Type*} [Finite I] (U : I → Strategy), LocalOrders U → ¬ Joint U diagonal :=
  ⟨diagonal_class.family, fun _ read ok => diagonal_strict (ok.compl read)⟩

end Rati.LogicalInduction.Compact.Profile
