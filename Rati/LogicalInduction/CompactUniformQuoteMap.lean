/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformScreen
import Rati.LogicalInduction.EffectiveMovingWidthMap

/-!
# Allowed prices need not lie in the unit interval

A change of units may give a quote outside the unit cube. The
same substitution in the policy preserves the profit of each
order when the change respects today's feasible payoffs. A
finite number of dates can be exempted.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}
variable {D : ℕ → Φ → Set ℚ} {A : Set ℚ} {x y ε : ℚ}
open AdaptiveGraded GradedClaims
open Universal Universal.Effective

variable {P Q : Market Φ ℚ} {i k n m : ℕ}

open Moving (QuoteMap)

/-- Selection with no bound on the public quotes. -/
def Selects (C V : Type*) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) :=
  ∀ e : (C → V) → ℕ → Policy Φ, Described e →
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, P u n j ∈ D n j) ∧
      ∀ u, Protects W eval (fun k => (e u k).toTrader) (P u)

theorem map_read (f : QuoteMap Φ Φ) (h : Described e) :
    Described fun u k => f.policy (e u k) :=
  fun k n P => (h k n (f.market P)).map (f.day n)

theorem Supplies.relabel {E : ℕ → Φ → Set ℚ} (f : QuoteMap Φ Φ)
    (bounded : ∀ j, ∃ B : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ B)
    (same : ∀ n ≥ m, ∀ w ∈ W.atDay n, ∀ j, eval w j = f.quote n (eval w) j)
    (permit : ∀ P : Market Φ ℚ, (∀ n j, P n j ∈ E n j) → ∀ n j, f.market P n j ∈ D n j)
    (h : Supplies C V W eval E) : Selects C V W eval D := by
  intro e visible
  obtain ⟨P, read, _, ok, safe⟩ := h _ (map_read f visible)
  refine ⟨fun u => f.market (P u), fun n => (read n).map (f.quote n),
    fun u => permit (P u) (ok u), fun u => protects_iff.mpr fun k win => ?_⟩
  have grace (n) (late : m ≤ n) (w) (live : w ∈ W.atDay n) :
      |dayProfit (f.market (P u)) eval ((e u k).toTrader (f.market (P u))) w n -
        dayProfit (P u) eval ((f.policy (e u k)).toTrader (P u)) w n| ≤ (1/2 : ℚ)^n := by
    have eq := f.day_profit (P u) n (((e u k).freeze (f.market (P u))).day n)
      (same n late w live)
    exact (abs_eq_zero.mpr (sub_eq_zero.mpr eq.symm)).trans_le (by positivity)
  obtain ⟨L, _, close⟩ := Reader.close_of_tail bounded Moving.mesh_cost ⟨m, grace⟩
  exact protects_iff.mp (safe u) k (Reader.exploits_of_gap (M := L) win
    fun n w hw => (le_abs_self _).trans (close n w hw))

end Uniform

end Rati.LogicalInduction.Compact
