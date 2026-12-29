/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSamples

/-!
# When the loss clause disappears

If every permitted assignment gives each trader some lower bound,
individual profit ceilings are the only financial data which must be
fixed before finite testing. The lower bounds can depend on the whole
assignment and need not be known in advance.
-/

namespace Rati.LogicalInduction.Compact

open Finset

variable {C V I World R : Type*} [LinearOrder R]
variable {T : Table C V I World R} {menu : C → Finset V} {b : I → R}
  {x : C → V}

abbrev Spot (I World : Type*) := I × ℕ × World

def Check (T : Table C V I World R) (b : I → R) (q : Spot I World) (x : C → V) :=
  q.2.2 ∈ (T q.1 q.2.1 x).live → (T q.1 q.2.1 x).mark q.2.2 ≤ b q.1

def Capped (T : Table C V I World R) (b : I → R) (x : C → V) :=
  ∀ i n w, w ∈ (T i n x).live → (T i n x).mark w ≤ b i

def FiniteChecks (menu : C → Finset V) (T : Table C V I World R) (b : I → R) :=
  ∀ (S : Finset (Spot I World)) (F : Finset C), ∃ x : C → V,
    (∀ q ∈ S, Check T b q x) ∧ ∀ c ∈ F, x c ∈ menu c

variable [Neg R]

omit [Neg R] in
theorem caps_iff (read : Pointwise T) :
    (∃ x, Allowed menu x ∧ Capped T b x) ↔ FiniteChecks menu T b := by
  constructor
  · rintro ⟨x, legal, cap⟩ S F
    exact ⟨x, fun _ _ => cap _ _ _, fun _ _ => legal _⟩
  intro trials
  have close (q : Spot I World) (x : C → V) (_ : Allowed menu x) (bad : ¬ Check T b q x) :
      ∃ F : Finset C, ∀ y, (∀ c ∈ F, x c = y c) → ¬ Check T b q y := by
    obtain ⟨F, good⟩ := read q.1 q.2 x
    refine ⟨F, fun y agree ok => bad fun live => ?_⟩
    obtain ⟨yes, pay⟩ := Prod.mk.inj (good y agree)
    exact pay.trans_le (ok (yes.mp live))
  obtain ⟨x, legal, cap⟩ := simultaneous menu (Check T b) close trials
  exact ⟨x, legal, fun i n w => cap (i, n, w)⟩

theorem Capped.safe (cap : Capped T b x) : Safe T x := by
  rintro i ⟨_, high⟩
  obtain ⟨n, w, live, win⟩ := high (b i)
  exact win.not_ge (cap i n w live)

theorem funded_iff (read : Pointwise T)
    (funded : ∀ x, Allowed menu x → ∀ i, ∃ A,
      ∀ n w, w ∈ (T i n x).live → -A ≤ (T i n x).mark w) :
    (∃ x, Allowed menu x ∧ Safe T x) ↔ ∃ b : I → R, FiniteChecks menu T b := by
  constructor
  · rintro ⟨x, legal, safe⟩
    have high (i) : ¬ ∀ B, ∃ n w, w ∈ (T i n x).live ∧ B < (T i n x).mark w :=
      fun win => safe i ⟨funded x legal i, win⟩
    push Not at high
    choose b cap using high
    exact ⟨b, (caps_iff read).mp ⟨x, legal, cap⟩⟩
  rintro ⟨b, trials⟩
  obtain ⟨x, legal, cap⟩ := (caps_iff read).mpr trials
  exact ⟨x, legal, cap.safe⟩

/-- A failure of simultaneous safety can be witnessed against every
prescribed vector of ceilings on finitely many trader-date-world triples.
The same triples work on every admissible input. -/
theorem escape (read : Pointwise T)
    (fail : ¬ ∃ x, Allowed menu x ∧ Safe T x) (b : I → R) :
    ∃ S : Finset (Spot I World), ∀ x, Allowed menu x → ∃ q ∈ S,
      q.2.2 ∈ (T q.1 q.2.1 x).live ∧ b q.1 < (T q.1 q.2.1 x).mark q.2.2 := by
  by_contra! miss
  apply fail
  have trials : FiniteChecks menu T b := by
    intro S F
    obtain ⟨x, legal, caps⟩ := miss S
    exact ⟨x, caps, fun _ _ => legal _⟩
  obtain ⟨x, legal, cap⟩ := (caps_iff read).mpr trials
  exact ⟨x, legal, cap.safe⟩

end Rati.LogicalInduction.Compact
