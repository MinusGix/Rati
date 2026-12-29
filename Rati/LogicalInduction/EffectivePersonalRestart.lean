/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonal

/-!
# Restarting a team with a fixed horizon

A restart suppresses the early orders and preserves access to the full
published history. The omitted prefix has a finite upper bound on every
plausible world, so any exploit is still an exploit after the restart.
Grouping readers by their personal horizons then gives countable teams.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Reader

variable {i : ℕ}

/-- Orders begin at time `t`, with the original calendar and history. -/
def restart (m : Team i) (t : ℕ) : Team i := fun k =>
  { choose := fun x =>
      { day := fun n hist => if t ≤ n then ((m k).choose x).day n hist else ⟨[]⟩
        causal := by
          intro n hist
          split
          · exact ((m k).choose x).causal n hist
          exact Nat.zero_le _ }
    finite := by
      intro n hist
      by_cases late : t ≤ n
      · simpa only [ite_eq_left late] using (m k).finite n hist
      simp only [ite_eq_right late]
      exact Set.finite_range_const
    listed := by
      intro x n hist j late
      dsimp only
      split
      · exact (m k).listed x n hist j late
      simp [DayStrategy.tradedClaims] }

theorem restart_zero (m : Team i) (s : Bool) (P : Prices) {n t : ℕ} (early : n < t) :
    (Calendar.Menu.desk s (restart m t)).trade P n = 0 := by
  refine Finsupp.ext fun j => firm_support projection
    (Calendar.Menu.frozen s (restart m t) P) P n j (fun k => ?_)
  simp [Calendar.Menu.frozen, Calendar.Menu.orders, restart, early.not_ge, DayStrategy.tradedClaims]

theorem restart_run (m : Team i) (s : Bool) (P : Prices) (t k : ℕ) :
    (restart m t k).run s P = shiftTrader t ((m k).run s P) := by
  funext n
  by_cases late : t ≤ n <;>
    simp [Calendar.Menu.run, Calendar.Menu.orders, restart, shiftTrader, ExprStrategy.toTrader,
      late, DayStrategy.toPortfolio]

/-- One bounded run of the restarted firm protects every original reader,
even if the restart date is chosen after observing the price path. -/
theorem restart_safe (m : Team i) (s : Bool) (t : ℕ) {P : Prices} (prices : UnitPrices P)
    (bound : ∃ H : ℚ, ∀ n, ∀ w ∈ stream.atDay n,
      worldProfit P payout ((Calendar.Menu.desk s (restart m t)).trade P) w n ≤ H) :
    IsLogicalInductorStream stream payout (Set.range fun k => (m k).run s P) P := by
  have safe := firm_safe projection (Calendar.Menu.frozen s (restart m t) P) P unit prices bound
  rintro _ ⟨k, rfl⟩ exploit
  have no : ¬ ExploitsStream stream payout P ((restart m t k).run s P) := safe _ ⟨k, rfl⟩
  rw [restart_run] at no
  let e := Calendar.Menu.frozen s m P k
  have nn : ∀ n ∈ Finset.range t, 0 ≤ (e.day n).l1Bound := fun n _ => (e.day n).l1Bound_nonneg
  refine no (Construction.shiftTrader_exploits t (Finset.sum_nonneg nn) ?_ exploit)
  intro n hn w hw
  exact (e.dayProfit_le_l1Bound P payout w n prices (unit w hw)).trans
    (Finset.single_le_sum nn (Finset.mem_range.mpr hn))

/-- Each reader has its own fixed number of days of advance trading. -/
structure Menu where
  horizon : ℕ
  reader : Calendar.Menu (fun n => n + horizon)

private theorem group {S : Set Menu} (count : S.Countable) :
    ∃ m : (i : ℕ) → Team i, ∀ r ∈ S, ∃ k, m r.horizon k = r.reader := by
  have each (i : ℕ) : (Menu.mk i ⁻¹' S).Countable := count.preimage (by
    intro a b eq
    cases eq
    rfl)
  let idle (i : ℕ) := Calendar.Menu.ofListed (h := fun n => n + i)
    (fun n => Nat.le_add_right n i) Corner.Menu.idle
  refine ⟨fun i => Set.enumerateCountable (each i) (idle i), ?_⟩
  rintro ⟨i, r⟩ hr
  exact Set.subset_range_enumerate (each i) (idle i) (show r ∈ Menu.mk i ⁻¹' S from hr)

/-- A market that works simultaneously for all horizon groups also
works for any two countable families of individual readers. -/
theorem of_teams
    (result : ∀ l r : (i : ℕ) → Team i, ∃ P : Prices, UnitPrices P ∧ ∀ i,
      IsLogicalInductorStream stream payout (Set.range fun k => (l i k).run false P) P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (r i k).run true P) P)
    {L R : Set Menu} (left : L.Countable) (right : R.Countable) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run true P) '' R) P := by
  obtain ⟨l, lc⟩ := group left
  obtain ⟨r, rc⟩ := group right
  obtain ⟨P, prices, safe⟩ := result l r
  refine ⟨P, prices, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨k, eq⟩ := lc m hm
    exact (safe m.horizon).1 _ ⟨k, congrArg (fun x => x.run false P) eq⟩
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨k, eq⟩ := rc m hm
  exact (safe m.horizon).2 _ ⟨k, congrArg (fun x => x.run true P) eq⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
