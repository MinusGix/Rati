/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPulseBlocks

/-!
# The exact condition for summable agreement of safe price paths

Inside one pulse both markets have identical overnight changes. Only the
entry and exit can cost variation, and together all these costs sum to at
most two. Thus without uniform contraction every safe market has another
safe market whose relative error vanishes but has unbounded finite totals.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
  {i k m n : ℕ} {V : R}

namespace Pulse

/-- Charge the height once for each listed boundary date. Through day n
only the first n+1 pulses can have begun. -/
private def charge (R : Type*) [Field R] (a : ℕ → ℕ) (n i : ℕ) : R :=
  ∑ k ∈ range (n + 1), if i = a k then height R k else 0

private theorem charge_nonneg (a : ℕ → ℕ) (n i : ℕ) : 0 ≤ charge R a n i :=
  sum_nonneg fun j _ => by split; exacts [(height_pos j).le, le_rfl]

private theorem charge_at (a : ℕ → ℕ) (hk : k ≤ n) :
    height R k ≤ charge R a n (a k) := by
  unfold charge
  refine le_trans ?_ (single_le_sum ?_ (mem_range.mpr (Nat.lt_succ_of_le hk)))
  · simp
  intro j _
  split
  · exact (height_pos j).le
  · exact le_rfl

private theorem total_charge (a : ℕ → ℕ) (m n : ℕ) :
    ∑ i ∈ Ico m n, charge R a n (i + 1) ≤ 1 := by
  rw [sum_Ico_add' (charge R a n)]
  unfold charge
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := height R) fun k _ => ?_) ?_
  · rw [sum_ite_eq']
    split
    · exact le_rfl
    · exact (height_pos _).le
  unfold height
  rw [Rati.Math.sum_half_pow_succ]
  exact sub_le_self _ (by positivity)

variable (D : Pulse W eval)

/-- Inside an interval the displacement cancels. On any other night
today's pulse must end and tomorrow's pulse must begin, if present. -/
private theorem overnight (P : Market Φ R) (hi : i < n) {q : Portfolio Φ R}
    (unit : Spread (W.atDay i) eval q 1) :
    |tick (D.market P) i q| ≤ |tick P i q| + charge R D.stop n (i + 1) +
      charge R D.start n (i + 1) := by
  by_cases same : ∃ k, D.Active k i ∧ D.Active k (i + 1)
  · obtain ⟨k, today, tomorrow⟩ := same
    have eq : tick (D.market P) i q = tick P i q := by
      rw [tick, D.on P today, D.on P tomorrow, value_add_left, value_add_left, tick]
      ring
    rw [eq]
    exact (le_add_of_nonneg_right (charge_nonneg ..)).trans
      (le_add_of_nonneg_right (charge_nonneg ..))
  have exit : |value (P i) q - value (D.market P i) q| ≤ charge R D.stop n (i + 1) := by
    by_cases h : ∃ k, D.Active k i
    · obtain ⟨k, active⟩ := h
      have hk : k ≤ n := ((D.mono.id_le k).trans active.1).trans hi.le
      have stop : i + 1 = D.stop k :=
        le_antisymm active.2 (le_of_not_gt fun lt => same
          ⟨k, active, active.1.trans (Nat.le_succ _), lt⟩)
      have bound := D.near P active q 1 zero_le_one unit
      rw [mul_one] at bound
      rw [stop]
      exact bound.trans (charge_at _ hk)
    simpa [D.off P h] using (charge_nonneg (R := R) D.stop n (i + 1))
  have enter : |value (P (i + 1)) q - value (D.market P (i + 1)) q| ≤
      charge R D.start n (i + 1) := by
    by_cases h : ∃ k, D.Active k (i + 1)
    · obtain ⟨k, active⟩ := h
      have hk : k ≤ n := ((D.mono.id_le k).trans active.1).trans hi
      have start : D.start k = i + 1 :=
        le_antisymm active.1 (le_of_not_gt fun lt => same
          ⟨k, ⟨Nat.le_of_lt_succ lt, (Nat.lt_succ_self _).trans active.2⟩, active⟩)
      have bound := D.near P active q 1 zero_le_one (unit.mono (W.anti (Nat.le_succ _)))
      rw [mul_one] at bound
      exact bound.trans (by simpa only [start] using (charge_at (R := R) D.start hk))
    simpa [D.off P h] using (charge_nonneg (R := R) D.start n (i + 1))
  unfold tick
  rw [abs_sub_comm (value (P (i + 1)) q)] at enter
  linarith only [enter, exit,
    abs_sub_le (value (D.market P (i + 1)) q) (value (P (i + 1)) q) (value (D.market P i) q),
    abs_sub_le (value (P (i + 1)) q) (value (P i) q) (value (D.market P i) q)]

theorem variation (var : VariationAt W eval P m V) :
    VariationAt W eval (D.market P) m (V + 2) := by
  intro n hn live H unit
  refine (sum_le_sum fun i hi => D.overnight P (mem_Ico.mp hi).2 (unit i hi)).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [var n hn live H unit, total_charge (R := R) D.stop m n,
    total_charge (R := R) D.start m n]

theorem safe [Archimedean R] (h : IsLogicalInductorStream W eval Set.univ P) :
    IsLogicalInductorStream W eval Set.univ (D.market P) := by
  obtain ⟨localCap, ⟨i, K, hk, deep⟩, j, V, var⟩ := unrestricted_iff.mp h
  obtain ⟨m, _, depth⟩ := (D.approaches P).depth (zero_le_one.trans hk) deep
    (show K < K + 1 by linarith)
  exact unrestricted_iff.mpr ⟨localCap, ⟨m, K + 1, by linarith, depth⟩, j, V + 2, D.variation var⟩

end Pulse

variable [Archimedean R]

/-- Even a vanishing error between two safe paths need not have a
finite total cost when uniform contraction fails. -/
theorem far_approaching_of_not_contracts (safe : IsLogicalInductorStream W eval Set.univ P)
    (bad : ¬ Contracts W eval) :
    ∃ Q, IsLogicalInductorStream W eval Set.univ Q ∧
      Approaches W eval P Q ∧ ¬ Close W eval P Q := by
  obtain ⟨D⟩ := Pulse.exists_of_failure bad
  exact ⟨D.market P, D.safe safe, D.approaches P, D.not_close P⟩

theorem far_of_not_contracts (safe : IsLogicalInductorStream W eval Set.univ P)
    (bad : ¬ Contracts W eval) :
    ∃ Q, IsLogicalInductorStream W eval Set.univ Q ∧ ¬ Close W eval P Q := by
  obtain ⟨Q, safeQ, _, far⟩ := far_approaching_of_not_contracts safe bad
  exact ⟨Q, safeQ, far⟩

/-- For any one safe reference market on a live stream, contraction is
exactly the condition that finite cost characterizes safety. -/
theorem contracts_iff_safe_iff_close (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Contracts W eval ↔
      ∀ Q, IsLogicalInductorStream W eval Set.univ Q ↔ Close W eval P Q := by
  refine ⟨fun c _ => c.safe_iff live safe, fun all => ?_⟩
  by_contra bad
  obtain ⟨Q, safeQ, far⟩ := far_of_not_contracts safe bad
  exact far ((all Q).mp safeQ)

end Rati.LogicalInduction.Universal
