/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactLanguage
import Rati.LogicalInduction.CompactRiskCriterion

/-!
# Compiling adaptive and funded traders across languages

The interpreter uses a derived claim's price at the date requested.
A policy sees the entire derived history, including earlier recipes.
Actual profit agrees at each live mark. Both the positive result about
selection and the negative result about funded static strategies
therefore transfer.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Language

open Universal Adaptive

variable {Φ Ψ World C V : Type*}
  {W : WorldStream World} {eval : World → Φ → ℚ} {v : World → Ψ → ℚ}
  {D : ℕ → Φ → Set ℚ} {E : ℕ → Ψ → Set ℚ}
  {n : ℕ} {w : World} {P : Market Φ ℚ}
  {k : ℚ}

open Risk (Backed Forces Fits)
open Uniform (Selects Described)

namespace Recipe

variable {r : Recipe Φ Ψ}

def strategy (r : Recipe Φ Ψ) (q : ExprStrategy Ψ ℚ) : ExprStrategy Φ ℚ where
  day n := r.day n (q.day n)
  causal n := (r.day_rank n _).trans (q.causal n)

def policy (r : Recipe Φ Ψ) (q : Policy Ψ) : Policy Φ where
  day n h := r.day n (q.day n (fun i => r.row i.val (h i)))
  causal n _ := (r.day_rank n _).trans (q.causal n _)

theorem profit (same : r.Realizes W eval v) (q : ExprStrategy Ψ ℚ)
    (P : Market Φ ℚ) (hw : w ∈ W.atDay n) :
    worldProfit P eval ((r.strategy q).toTrader P) w n =
      worldProfit (r.market P) v (q.toTrader (r.market P)) w n :=
  sum_congr rfl fun i hi =>
    r.day_profit P i _ (same i w (W.anti (Nat.le_of_lt_succ (mem_range.mp hi)) hw))

theorem adaptive_profit (same : r.Realizes W eval v) (q : Policy Ψ)
    (P : Market Φ ℚ) (hw : w ∈ W.atDay n) :
    worldProfit P eval ((r.policy q).toTrader P) w n =
      worldProfit (r.market P) v (q.toTrader (r.market P)) w n :=
  profit same (q.freeze (r.market P)) P hw

theorem exploit (same : r.Realizes W eval v) (q : Policy Ψ)
    (win : ExploitsStream W v (r.market P) (q.toTrader (r.market P))) :
    ExploitsStream W eval P ((r.policy q).toTrader P) := by
  obtain ⟨⟨B, funded⟩, gain⟩ := win
  refine ⟨⟨B, fun n w hw => (funded n w hw).trans_eq (adaptive_profit same q P hw).symm⟩,
    fun L => ?_⟩
  obtain ⟨n, w, hw, high⟩ := gain L
  exact ⟨n, w, hw, high.trans_eq (adaptive_profit same q P hw).symm⟩

theorem described {e : (C → V) → ℕ → Policy Ψ} (r : Recipe Φ Ψ) (h : Described e) :
    Described fun u k => r.policy (e u k) :=
  fun k n P => (h k n (r.market P)).map (r.day n)

def Permits (r : Recipe Φ Ψ) (D : ℕ → Φ → Set ℚ) (E : ℕ → Ψ → Set ℚ) :=
  ∀ P : Market Φ ℚ, Fits D P → Fits E (r.market P)

/-- Keep the base path as a witness. Every price identity in a row
holds simultaneously, including agreements between different names. -/
theorem publish (same : r.Realizes W eval v) (can : Selects C V W eval D)
    {e : (C → V) → ℕ → Policy Ψ} (visible : Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Fits D (P u)) ∧ ∀ u,
        Protects W v (fun k => (e u k).toTrader) (r.market (P u)) := by
  obtain ⟨P, read, fit, safe⟩ := can _ (r.described visible)
  exact ⟨P, read, fit, fun u => protects_iff.mpr fun k win =>
    protects_iff.mp (safe u) k (exploit same _ win)⟩

theorem select (same : r.Realizes W eval v) (pass : r.Permits D E)
    (can : Selects C V W eval D) : Selects C V W v E := by
  intro e visible
  obtain ⟨P, read, fit, safe⟩ := publish same can visible
  exact ⟨fun u => r.market (P u), fun n => (read n).map (r.row n),
    fun u => pass _ (fit u), safe⟩

theorem backed (same : r.Realizes W eval v) {q : ExprStrategy Ψ ℚ}
    (fund : Backed W v q) : Backed W eval (r.strategy q) :=
  fun P n w hw => (fund _ n w hw).trans_eq (profit same q P hw).symm

theorem forces (same : r.Realizes W eval v) (pass : r.Permits D E)
    {q : ExprStrategy Ψ ℚ} (win : Forces W v E q) : Forces W eval D (r.strategy q) := by
  intro B
  obtain ⟨N, force⟩ := win B
  refine ⟨N, fun P fit => ?_⟩
  obtain ⟨n, lt, w, hw, gain⟩ := force _ (pass P fit)
  exact ⟨n, lt, w, hw, gain.trans_eq (profit same q P hw).symm⟩

end Recipe

end Language

end Rati.LogicalInduction.Compact
