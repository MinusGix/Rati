/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpread

/-!
# Exact hedging for spread observations

One share of the original claim is replicated by a long position in
its copy and a short position in the reference claim. Translate every
price expression and earlier price vector using the same spread. The
hedge preserves profits on every original world. On the new all-zero
world it earns the profit of the original all-one world.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {v : World}

namespace Hedge

/-- Read each simulated quote using two prices from the same date. -/
def feature : ExpressibleFeature Φ ℚ → ExpressibleFeature (Option Φ) ℚ
  | .const c => .const c
  | .price n j => .sub (.const 1) (.sub (.price n none) (.price n (some j)))
  | .add f g => .add (feature f) (feature g)
  | .mul f g => .mul (feature f) (feature g)
  | .max f g => .max (feature f) (feature g)
  | .safeInv f => .safeInv (feature f)

theorem feature_rank (f : ExpressibleFeature Φ ℚ) : (feature f).rank = f.rank := by
  induction f <;> simp [feature, ExpressibleFeature.rank, *]

theorem feature_eval (P : Market (Option Φ) ℚ) (f : ExpressibleFeature Φ ℚ) :
    (feature f).eval P = f.eval (view P) := by
  induction f <;> simp [feature, ExpressibleFeature.eval, view, *]

/-- Pair each signed order with its opposite on the reference claim. -/
def day (d : DayStrategy Φ ℚ) : DayStrategy (Option Φ) ℚ :=
  ⟨d.orders.flatMap fun p => [(some p.1, feature p.2), (none, .neg (feature p.2))]⟩

theorem day_rank (d : DayStrategy Φ ℚ) : (day d).rank = d.rank := by
  obtain ⟨l⟩ := d
  unfold day DayStrategy.rank
  induction l <;> simp [feature_rank, *]

theorem day_profit (top : ∀ j, eval v j = 1) (P : Market (Option Φ) ℚ)
    (d : DayStrategy Φ ℚ) (w : Option World) (n : ℕ) :
    portfolioProfit P (pay eval) ((day d).toPortfolio P) w n =
      portfolioProfit (view P) eval (d.toPortfolio (view P)) (w.getD v) n := by
  obtain ⟨l⟩ := d
  unfold day DayStrategy.toPortfolio
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons,
      portfolioProfit_add, portfolioProfit_single, ExpressibleFeature.eval_neg, feature_eval, ih]
    cases w <;> simp [pay, top, view] <;> ring

def policy (r : Policy Φ) : Policy (Option Φ) where
  day n h := day (r.day n fun i j => 1 - (h i none - h i (some j)))
  causal n _ := (day_rank _).trans_le (r.causal n _)

end Hedge

/-- This rule uses only the signal component of the observation. -/
def hedge (r : σ → Policy Φ) : Rule σ Φ := fun a => Hedge.policy (r a.2)

/-- The spread signal equals the original signal in the simulated market,
including for quotes outside the unit interval. -/
theorem hedge_profit (top : ∀ j, eval v j = 1) (s : ℕ → ℚ → σ) (pin : ℕ → Bool)
    (claim : ℕ → Φ) (r : σ → Policy Φ) (P : Market (Option Φ) ℚ)
    (w : Option World) (n : ℕ) :
    worldProfit P (pay eval) (execute s pin claim (hedge r) P) w n =
      worldProfit (view P) eval (Moving.execute s claim r (view P)) (w.getD v) n := by
  apply Finset.sum_congr rfl
  intro i _
  have read : (answer s pin claim i (P i)).2 = s i (1 - view P i (claim i)) := by
    simp [answer, view]
  simp only [dayProfit, execute, hedge, read, Moving.execute]
  exact Hedge.day_profit top P ((r (s i (1 - view P i (claim i)))).day i
    (fun j => view P j.val)) w i

/-- The additional failure world duplicates an attainable profit at every date.
All original profits are still attainable on the corresponding original worlds. -/
theorem hedge_exploits_iff (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    (s : ℕ → ℚ → σ) (pin : ℕ → Bool) (claim : ℕ → Φ) (r : σ → Policy Φ)
    (P : Market (Option Φ) ℚ) :
    ExploitsStream (worlds W) (pay eval) P (execute s pin claim (hedge r) P) ↔
      ExploitsStream W eval (view P) (Moving.execute s claim r (view P)) := by
  have keep (n : ℕ) (w : Option World) (hw : w ∈ (worlds W).atDay n) :
      w.getD v ∈ W.atDay n := by
    cases w with
    | none => exact W.limit_subset n live
    | some _ => exact some_mem.mp hw
  have eq := hedge_profit top s pin claim r P
  constructor
  · rintro ⟨⟨B, risk⟩, high⟩
    refine ⟨⟨B, fun n w hw => ?_⟩, fun M => ?_⟩
    · have h := risk n (some w) (some_mem.mpr hw)
      rw [eq] at h
      exact h
    obtain ⟨n, w, hw, hit⟩ := high M
    rw [eq] at hit
    exact ⟨n, w.getD v, keep n w hw, hit⟩
  rintro ⟨⟨B, risk⟩, high⟩
  refine ⟨⟨B, fun n w hw => ?_⟩, fun M => ?_⟩
  · rw [eq]
    exact risk n _ (keep n w hw)
  obtain ⟨n, w, hw, hit⟩ := high M
  refine ⟨n, some w, some_mem.mpr hw, ?_⟩
  rw [eq]
  exact hit

/-- A universal attack transfers to any schedule for revealing one exact quote. -/
theorem attack (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool)
    (bad : ∃ r : σ → Policy Φ, ∀ Q : Market Φ ℚ,
      ExploitsStream W eval Q (Moving.execute s claim r Q)) :
    ∃ r : Rule σ Φ, ∀ P : Market (Option Φ) ℚ,
      ExploitsStream (worlds W) (pay eval) P (execute s pin claim r P) := by
  obtain ⟨r, wins⟩ := bad
  exact ⟨hedge r, fun P => (hedge_exploits_iff live top s pin claim r P).mpr (wins _)⟩

/-- The singleton family containing the hedge witnesses failure of protection. -/
theorem not_protects (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool)
    (bad : ∃ r : σ → Policy Φ, ∀ Q : Market Φ ℚ,
      ExploitsStream W eval Q (Moving.execute s claim r Q)) :
    ¬ Protects W eval s pin claim := by
  obtain ⟨r, wins⟩ := attack live top pin bad
  intro protects
  obtain ⟨P, _, safe⟩ := protects {r} (Set.countable_singleton _)
  exact safe _ ⟨r, Set.mem_singleton r, rfl⟩ (wins P)

end Rati.LogicalInduction.Universal.Effective.Spread
