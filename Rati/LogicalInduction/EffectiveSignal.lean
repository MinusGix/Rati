/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderExistence

/-!
# Trading on a signal with arbitrarily many possible values

One signal describes today's discount. Conditional on that signal, the
trader may use any adaptive policy. This includes every use of previous
signals, which are determined by past prices. There is no finiteness
condition on the set of possible signals.
-/

namespace Rati.LogicalInduction.Universal.Effective.Signal

open Adaptive Reader

variable {σ Φ World : Type*} {signal : ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

/-- A single signal value occurs in every open subinterval. -/
def DenseAnswer (signal : ℚ → σ) (a c : ℚ) (b : σ) : Prop :=
  ∀ l u : ℚ, a < l → l < u → u < c → ∃ d : ℚ, l < d ∧ d < u ∧ signal d = b

/-- A different answer may be used as the left endpoint approaches zero. -/
def Interior (signal : ℚ → σ) : Prop :=
  ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∀ a : ℚ, 0 < a → a < c → ∃ b : σ, DenseAnswer signal a c b

/-- Current orders may depend arbitrarily on today's signal. -/
noncomputable def execute (signal : ℚ → σ) (claim : ℕ → Φ) (r : σ → Policy Φ)
    (P : Market Φ ℚ) : Trader Φ ℚ :=
  fun n => (r (signal (1 - P n (claim n)))).toTrader P n

theorem causal (signal : ℚ → σ) (claim : ℕ → Φ) (r : σ → Policy Φ) :
    IsCausal (execute signal claim r) := by
  intro P Q n eq
  unfold execute
  rw [eq n le_rfl]
  exact Policy.isCausal _ _ _ _ eq

def Protects (W : WorldStream World) (eval : World → Φ → ℚ)
    (signal : ℚ → σ) (claim : ℕ → Φ) : Prop :=
  ∀ C : Set (σ → Policy Φ), C.Countable → ∃ P : Market Φ ℚ, UnitPrices P ∧
    IsLogicalInductorStream W eval ((fun r => execute signal claim r P) '' C) P

end Rati.LogicalInduction.Universal.Effective.Signal
