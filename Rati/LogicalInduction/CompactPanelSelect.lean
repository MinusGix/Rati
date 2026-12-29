/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelOrders
import Rati.LogicalInduction.UniversalWeights

/-!
# A single rule with finite observations of the policy descriptions

Only the first n+1 lists of orders play a role on date n. The
selection theorem needs a reference safe against all schedules.
Contraction plays no role in this direction.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

abbrev Book (Φ : Type*) (n : ℕ) := Fin (n + 1) → DayStrategy Φ ℚ

abbrev Rule (Φ : Type*) := (n : ℕ) → Market Φ ℚ → Book Φ n → Φ → ℚ

def today (p : ℕ → Policy Φ) (n : ℕ) (H : Market Φ ℚ) : Book Φ n :=
  fun k => ((p k.val).freeze H).day n

namespace Rule

variable (r : Rule Φ) (p : ℕ → Policy Φ) {f : (C → V) → ℕ → Policy Φ}

def history : ℕ → Market Φ ℚ
  | 0 => 0
  | n + 1 =>
    let H := history n
    Function.update H n (r n H (today p n H))

def market (n : ℕ) := history r p (n + 1) n

theorem past (n i : ℕ) (lt : i < n) : history r p n i = market r p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = n
    · subst i; rfl
    rw [history, Function.update_of_ne eq]
    exact ih (by omega)

theorem row (n : ℕ) :
    market r p n = r n (history r p n) (today p n (history r p n)) := by
  rw [market, history, Function.update_self]

theorem replay (n : ℕ) (k : Fin (n + 1)) :
    (today p n (history r p n) k).toPortfolio (history r p (n+1)) =
      (p k.val).toTrader (market r p) n := by
  unfold today
  rw [(p k.val).freeze_agree (past r p n) n le_rfl]
  exact DayStrategy.toPortfolio_causal _ fun i le =>
    past r p (n+1) i (Nat.lt_succ_of_le (le.trans (((p k.val).freeze _).causal n)))

theorem observes (visible : Uniform.Described f) (n : ℕ) :
    Reads (fun u => history r (f u) n) := by
  induction n with
  | zero => exact Reads.const _
  | succ n ih =>
    have lists (H : Market Φ ℚ) : Reads fun u => today (f u) n H := by
      intro u
      obtain ⟨F, good⟩ := Reads.finite (u := fun k : Fin (n + 1) =>
        fun v => ((f v k.val).freeze H).day n) (fun k => visible k.val n H) univ u
      exact ⟨F, fun v agree => funext fun k => good v agree k (mem_univ _)⟩
    simp only [history]
    exact ih.bind (u := fun H u => Function.update H n (r n H (today (f u) n H)))
      fun H => (lists H).map fun L => Function.update H n (r n H L)

end Rule

/-- A finite clearing rule can be replayed on adaptively
submitted books. Each policy enters after a finite delay. -/
theorem select_of_clearing {g : ℕ → ℚ} (safe : IsLogicalInductorStream W eval Set.univ Q)
    (pay : FiniteCost g)
    (step : ∀ (n : ℕ) (H : Market Φ ℚ) (L : Book Φ n),
      ∃ p ∈ D n, m ≤ n → ∀ k, Slippage (W.atDay n) eval p (Q n) (g n)
        ((L k).toPortfolio (Function.update H n p))) :
    Selects C V W eval D := by
  choose r inside tracks using step
  intro f visible
  refine ⟨fun u => Rule.market r (f u),
    fun n => (Rule.observes r visible (n+1)).map (fun H => H n),
    fun u n => ?_, fun u => protects_iff.mpr fun k => ?_⟩
  · change Rule.market r (f u) n ∈ D n
    rw [Rule.row]
    exact inside ..
  apply Slippage.protects (t := max m k) safe pay
  intro n late
  obtain ⟨start, active⟩ := max_le_iff.mp late
  let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le active⟩
  have eq := Rule.replay r (f u) n i
  rw [Rule.history] at eq
  have mark := tracks n (Rule.history r (f u) n)
    (today (f u) n (Rule.history r (f u) n)) start i
  rw [eq, ← Rule.row r (f u) n] at mark
  exact mark

theorem Scaled.Budget.select (safe : IsLogicalInductorStream W eval Set.univ Q)
    (pass : Scaled.Budget W eval Q D) : Selects C V W eval D := by
  obtain ⟨filled, m, g, cost, test⟩ := pass
  apply select_of_clearing (m := m) safe (cost.add Effective.Moving.mesh_cost)
  intro n past L
  by_cases late : m ≤ n
  · obtain ⟨p, hit, clear⟩ := (test n late).clear n past L
      (ε := (1/2 : ℚ)^n) (by positivity)
    exact ⟨p, hit, fun _ => clear⟩
  obtain ⟨p, hit⟩ := filled n
  exact ⟨p, hit, fun hi => (late hi).elim⟩

theorem Budget.select (bounded : ∃ t, Bounded (W.atDay t) eval)
    (safe : IsLogicalInductorStream W eval Set.univ Q)
    (cost : Budget W eval Q D) : Selects C V W eval D := by
  obtain ⟨t, cap⟩ := bounded
  refine Scaled.Budget.select safe ((Scaled.budget_iff ?_).mpr cost)
  apply Filter.eventually_atTop.2
  exact ⟨t, fun n late j => .inl (by
    obtain ⟨b, bound⟩ := cap j
    exact ⟨b, fun w hw => bound w (W.anti late hw)⟩)⟩

end Panel

end Rati.LogicalInduction.Compact
