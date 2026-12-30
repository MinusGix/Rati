/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceMarket
import Rati.LogicalInduction.CompactExistenceTree

/-!
# Witness tests as funded traders

Only a single fresh quote is needed for the current order. Earlier
quotes can specify a proposed branch and a finite set of external
bits can be used to check the appropriate nodes.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {F : Bits → I → Path → Bits}

def Early (F : Bits → I → Path → Bits) :=
  ∀ u i n P Q, (∀ j < n, P j j = Q j j) → F u i P n = F u i Q n

def Read (F : Bits → I → Path → Bits) :=
  ∀ i n, Reads fun x => F (parameter x) i (market x) n

def bet (F : Bits → I → Path → Bits) : Family I := fun u i P => Pulse.trade (F u i P) P

def Timely (T : Family I) := ∀ u i, IsCausal (T u i)

def Funded (T : Family I) := ∀ u i, Profile.Funded (T u i)

theorem Early.causal (early : Early F) : Timely (bet F) := by
  intro u i P Q n eq
  have same (j) (le : j ≤ n) := early u i j P Q fun k lt =>
    congrFun (eq k (lt.le.trans le)) k
  exact Pulse.congr same (fun j le => congrFun (eq j le) j)

theorem Read.locality (read : Read F) : Local (bet F) := by
  intro i n x
  obtain ⟨A, see⟩ := Reads.finite (u := fun j x => F (parameter x) i (market x) j)
    (read i) (range (n+1)) x
  obtain ⟨B, prices⟩ := Reads.finite (u := fun j x => market x j j)
    (fun j => price_reads j j) (range (n+1)) x
  refine ⟨A ∪ B, fun y eq => Pulse.congr ?_ ?_⟩
  · exact fun j le => see y (fun t ht => eq t (mem_union_left _ ht))
      j (mem_range.mpr (Nat.lt_succ_of_le le))
  exact fun j le => prices y (fun t ht => eq t (mem_union_right _ ht))
    j (mem_range.mpr (Nat.lt_succ_of_le le))

theorem bet_funded (F : Bits → I → Path → Bits) : Funded (bet F) :=
  fun _ _ _ => Pulse.floor _ _

theorem bet_iff :
    Protects bits bitPayoff (bet F u) P ↔ ∀ i, Profile.Quiet (F u i P) :=
  protects_iff.trans (forall_congr' fun _ => (Pulse.wins _ _).not.trans Profile.quiet_iff.symm)

theorem inspected (read : LocalRule L) (xs : List ℕ) :
    Reads fun x => L (parameter x) xs :=
  (read xs).comp (u := parameter) param_reads

theorem diag_read (n : ℕ) (x : Input) :
    ∃ C : Finset ℕ, ∀ y : Input, (∀ j ∈ C, x j = y j) →
      ∀ j < n, market x j j = market y j j := by
  obtain ⟨C, law⟩ := Reads.finite (u := fun j x => market x j j)
    (fun j => price_reads j j) (range n) x
  exact ⟨C, fun y eq j lt => law y eq j (mem_range.mpr lt)⟩

theorem upper_one {T : Family Unit} (read : Local T) (D : Prices) : Analytic (region T D) :=
  upper read D

end Existence

end Rati.LogicalInduction.Compact
