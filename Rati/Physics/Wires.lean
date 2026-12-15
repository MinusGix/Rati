/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.Experiment
public import Rati.Physics.Forecast
public import Mathlib.Data.Fintype.BigOperators

/-!
# Identical passive signals, different wiring

The passive signal X copies Z. Y either follows X or reads Z directly.
Inverting X reveals the wiring. The same experiment also quantifies the
forecasting cost of being unable to observe the intervention's result.
-/

@[expose] public section

namespace Rati.Physics.Wires

open Forecast

structure State where
  relay : Bool
  z : Bool
  x : Bool
  y : Bool

def step (s : State) : State := { s with y := if s.relay then s.x else s.z }

/-- A shared installation protocol for either hidden wiring. -/
def install (z invert relay : Bool) : State :=
  ⟨relay, z, if invert then !z else z, z⟩

/-- Read Y one tick after installation. -/
def signal (z : Bool) : Experiment Bool Bool Bool :=
  (dynamics step (install z)).observe fun h => (h 1).y

theorem passive (z relay : Bool) : (signal z).run false relay = z := by
  cases relay <;> rfl

theorem probe (z relay : Bool) : (signal z).run true relay = (if relay then !z else z) := by
  cases relay <;> rfl

/-- Even the entire passive output history is identical at fixed Z. -/
theorem passive_forever (z relay : Bool) (t : ℕ) :
    ((dynamics step (install z)).run false relay t).y = z := by
  have h : step (install z false relay) = install z false relay := by cases relay <;> rfl
  exact congrArg State.y (Function.iterate_fixed h t)

/-- Forgetting the wiring works passively. With inversion, every sufficient view
must distinguish the two contexts. -/
theorem wiring_required (z : Bool) :
    ((signal z).restrict (fun _ : Unit => false)).Sufficient (fun _ => ()) ∧
    ∀ {A : Type} (view : Bool → A), (signal z).Sufficient view ↔ Function.Injective view := by
  constructor
  · intro a b _
    funext i
    exact (passive z a).trans (passive z b).symm
  · intro A view
    refine ⟨fun h a b he => ?_, fun h => h.factorsThrough _⟩
    have eq : (signal z).run true a = (signal z).run true b := congrFun (h he) true
    rw [probe, probe] at eq
    cases a <;> cases b <;> cases z <;> simp_all

/-- A local circuit forecasts Y under inversion with Z fixed to false.
Both layouts feed it the same passive signal. -/
def target (relay : Bool) : ℚ := if (signal false).run true relay then 1 else 0

def weights (r b : ℚ) (relay : Bool) : ℚ := if relay then r else b

theorem passive_loss (r b : ℚ) (report : Bool → ℚ) :
    loss (weights r b) target (report ∘ (signal false).run false) =
      pairLoss r b (report false) := by
  simp [loss, weights, target, passive, probe, pairLoss]

/-- With access to a reset probe, reporting the observed bit is exact. -/
theorem probe_loss (r b : ℚ) :
    loss (weights r b) target ((fun y : Bool => if y then 1 else 0) ∘
      (signal false).run true) = 0 := by
  simp [loss, target]

/-- The same passive evidence supports different optimal reports under different
external scoring rules. No report minimizes both losses. -/
theorem no_common_report :
    ¬ ∃ p : ℚ, (∀ q, pairLoss 1 1 p ≤ pairLoss 1 1 q) ∧
      (∀ q, pairLoss 2 1 p ≤ pairLoss 2 1 q) := by
  rintro ⟨p, h₁, h₂⟩
  have eq : p = 1 / (1 + 1) := by
    by_contra hn
    exact (not_lt_of_ge (h₁ _)) (pairLoss_strict 1 1 p (by norm_num) hn)
  exact (not_lt_of_ge (h₂ _)) (pairLoss_strict 2 1 p (by norm_num) (by rw [eq]; norm_num))

end Rati.Physics.Wires
