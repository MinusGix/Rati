/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMovingExistence
import Rati.LogicalInduction.EffectiveMovingGate
import Rati.LogicalInduction.EffectiveMovingWidth

/-!
# The exact criterion on claims with varying maximum losses

If the observed claim may lose at most u today, can actually lose u,
and is settled at one tomorrow, rescale the signal by u. A market can
protect any countable family if and only if the normalized signals
admit a common interval after a finite total of left-end exclusions.
Here u is positive but need not be bounded away from zero.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Adaptive Reader

variable {σ Φ World : Type*} {s : ℕ → ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}

variable {u : ℕ → ℚ}

/-- The positive direction uses only a valuation paying one in
the limit. The date when the proof arrives need not be known. -/
theorem Width.market (h : Width W eval claim u)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {v : World} (live : v ∈ W.limit) (top : ∀ n, eval v (claim n) = 1)
    (rich : Windows (scale s u)) : Protects W eval s claim :=
  h.protects (rich.protects (extendedEval_unit claim u unit) live
    (extendedEval_top u top) h.extendedEval_zero)

/-- When the condition fails, a single policy exploits even markets
which publish prices outside the unit interval. -/
theorem Width.attack (h : Width W eval claim u)
    (settled : ∀ n, ∀ w ∈ W.atDay (n + 1), eval w (claim n) = 1)
    (lack : ¬ Windows (scale s u)) :
    ∃ r : σ → Policy Φ, ∀ P : Market Φ ℚ, ExploitsStream W eval P (execute s claim r P) := by
  obtain ⟨r, diag, win⟩ := exploits_all_of_not_windows lack
  exact ⟨(rescale claim u).compile r, fun P => h.exploits_at settled r diag P (win _)⟩

theorem Width.protects_iff (h : Width W eval claim u)
    (settled : ∀ n, ∀ w ∈ W.atDay (n + 1), eval w (claim n) = 1)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Protects W eval s claim ↔ Windows (scale s u) := by
  obtain ⟨v, hv⟩ := live
  refine ⟨fun can => ?_, h.market unit hv (fun n => settled n v (Set.mem_iInter.mp hv _))⟩
  by_contra lack
  exact h.not_protects settled (exploits_of_not_windows lack) can

/-- Protecting one rule at a time is equivalent to protecting each
countable family, even if the individual markets may use any quotes. -/
theorem Width.individual_iff (h : Width W eval claim u)
    (settled : ∀ n, ∀ w ∈ W.atDay (n + 1), eval w (claim n) = 1)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    (∀ r : σ → Policy Φ, ∃ P : Market Φ ℚ, ¬ ExploitsStream W eval P (execute s claim r P)) ↔
      Protects W eval s claim := by
  constructor
  · intro each
    rw [h.protects_iff settled unit live]
    by_contra lack
    obtain ⟨r, win⟩ := h.attack settled lack
    obtain ⟨P, safe⟩ := each r
    exact safe (win P)
  intro can r
  obtain ⟨P, _, safe⟩ := can _ (Set.countable_singleton r)
  exact ⟨P, safe _ ⟨r, rfl, rfl⟩⟩

theorem fresh_iff (fresh : Fresh W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Protects W eval s claim ↔ Windows s := by
  have h : Width W eval claim (fun _ => 1) := by
    refine ⟨fun _ => one_pos, fun _ => le_rfl, fun n w hw => ?_, fun n => ?_⟩
    · rw [sub_self]
      exact unit w (W.anti (Nat.zero_le _) hw) _
    rw [sub_self]
    exact fresh.zero n
  rw [h.protects_iff fresh.one unit live]
  have eq : scale s (fun _ => 1) = s := by funext n d; simp [scale]
  rw [eq]

open OpenFrontier

theorem bits_iff : Protects bits bitPayoff s id ↔ Windows s := by
  apply fresh_iff
  · exact ⟨fun n => ⟨fun i => decide (i < n), fun i hi => by simp [hi],
      by simp [bitPayoff]⟩, fun n w hw => by simp [bitPayoff, hw n (Nat.lt_succ_self _)]⟩
  · exact fun w _ j => by unfold bitPayoff; split <;> simp
  exact ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩

end Rati.LogicalInduction.Universal.Effective.Moving
