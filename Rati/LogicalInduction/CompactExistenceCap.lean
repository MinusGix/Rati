/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceSolver

/-!
# Choosing prices at a fixed profit ceiling

Fixing a common ceiling closes the set of solutions. Each prefix
extension question is the same capped problem on smaller menus,
so its answer is closed in the external parameter for finite menus.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Cap

def decode (a : ℕ → ℚ) : Path := fun n j => a (Nat.pair n j)

def encode (P : Path) (n : ℕ) := P n.unpair.1 n.unpair.2

theorem decode_encode (P : Path) : decode (encode P) = P := by
  funext n j
  simp [encode, decode]

def Meets (T : Family I) (D : Prices) (k : ℕ) (u : Bits) (P : Path) :=
  Admits D P ∧ ∀ i n w, w ∈ bits.atDay n → worldProfit P bitPayoff (T u i P) w n ≤ k

def pass (T : Family I) (D : Prices) (k : ℕ) (u : Bits) (x : ℕ → ℚ) :=
  Meets T D k u (decode x)

theorem fiber (h : Local T) (D : Prices) (k : ℕ) (u : Bits) :
    Closed {x | pass T D k u x} := by
  let legal (c : ℕ × ℕ) := {x | decode x c.1 c.2 ∈ D c.1 c.2}
  let cost (a : I × ℕ) := {x | ∀ w ∈ bits.atDay a.2,
    worldProfit (decode x) bitPayoff (T u a.1 (decode x)) w a.2 ≤ k}
  have leg (c) : Closed (legal c) :=
    closed_of_reads (Reads.get (Nat.pair c.1 c.2)) (· ∈ D c.1 c.2)
  have orders := h.compose (f := fun _ => u) (g := decode)
    (fun _ => Reads.const _) (fun n j => Reads.get (Nat.pair n j))
  have cap (a) : Closed (cost a) :=
    closed_of_reads (through_day (P := decode) (fun n j => Reads.get (Nat.pair n j))
      (orders a.1) bitPayoff a.2) (fun f => ∀ w ∈ bits.atDay a.2, f w ≤ k)
  intro x fail
  by_cases ok : Admits D (decode x)
  · have bad : x ∉ {y | ∀ a, y ∈ cost a} := fun all =>
      fail ⟨ok, fun i n => all (i, n)⟩
    obtain ⟨m, miss⟩ := Closed.all cap x bad
    exact ⟨m, fun y eq yes => miss y eq fun a => yes.2 a.1 a.2⟩
  have bad : x ∉ {y | ∀ c, y ∈ legal c} := fun all => ok fun n j => all (n, j)
  obtain ⟨m, miss⟩ := Closed.all leg x bad
  exact ⟨m, fun y eq yes => miss y eq fun c => yes.1 c.1 c.2⟩

def narrow (D : Prices) (p : Fin n → ℚ) : Prices := fun i j =>
  {q | q ∈ D i j ∧ ∀ h : Nat.pair i j < n, p ⟨_, h⟩ = q}

theorem finite (thin : FiniteMenus D) (p : Fin n → ℚ) : FiniteMenus (narrow D p) :=
  fun i j => (thin i j).subset fun _ h => h.1

theorem viable (T : Family I) (D : Prices) (k : ℕ) (p : Fin n → ℚ) :
    Viable (pass T D k) p = capped T (narrow D p) k := by
  ext u
  constructor
  · rintro ⟨x, ⟨legal, cap⟩, eq⟩
    exact ⟨_, fun i j => ⟨legal _ _, fun lt => eq ⟨_, lt⟩⟩, cap⟩
  rintro ⟨P, legal, cap⟩
  refine ⟨encode P, ?_, fun i => ?_⟩
  · rw [pass, decode_encode]
    exact ⟨fun a b => (legal a b).1, cap⟩
  have lt : Nat.pair i.val.unpair.1 i.val.unpair.2 < n := by simp
  have yes := (legal _ _).2 lt
  exact (congrArg p (Fin.ext (Nat.pair_unpair i.val).symm)).trans yes

theorem choose (h : Local T) (thin : FiniteMenus D) (k : ℕ) :
    ∃ f : Bits → Path, Visible f ∧ ∀ u ∈ capped T D k, Meets T D k u (f u) := by
  have test (m) (p : Fin m → ℚ) : Borel (Viable (pass T D k) p) := by
    rw [viable]
    exact .basic (capped_closed h (finite thin p) k)
  obtain ⟨g, seen, ok⟩ := select_closed (fiber h D k) test
  refine ⟨fun u => decode (g u), fun n j => seen (Nat.pair n j), fun u yes => ok u ?_⟩
  obtain ⟨P, legal, cap⟩ := yes
  exact ⟨encode P, by rw [pass, decode_encode]; exact ⟨legal, cap⟩⟩

end Cap

end Existence

end Rati.LogicalInduction.Compact
