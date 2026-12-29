/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalVariation

/-!
# A characterization of protection against every trading schedule

For individually bounded claims, two independent conditions suffice.
At unit risk the gain must be uniformly bounded on every sufficiently
late date. Across dates, the total absolute price change of positions with
unit payoff range
must be uniformly bounded, allowing a new portfolio every night.

`unrestricted_iff` handles arbitrary unbounded payoffs as well. `eventual_wealth` and
`one_day_of_wealth` identify the optimal asymptotic capital bound up to
arbitrarily small slack. All comparisons concern the full logical induction
criterion, including profits in worlds which later disappear.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

variable {m n : ℕ} {K B V : R}

/-- If cumulative overnight earnings have stayed below `B`, marking the
current holdings at the current quote can cost at most `B+1`. Daily depth
bounds the other side too. -/
private theorem mark_bounds (H : Trader Φ R)
    (risk : ∀ w ∈ W.atDay n, -1 ≤ worldProfit P eval (rebalance H) w n)
    (center : Centered (W.atDay n) eval (P n) K) (hb : 0 ≤ B)
    (cash : ∑ i ∈ Finset.range n, tick P i (H i) ≤ B)
    (w : World) (hw : w ∈ W.atDay n) :
    -(1+B) ≤ portfolioProfit P eval (H n) w n ∧
      portfolioProfit P eval (H n) w n ≤ K * (1+B) := by
  have floor (v : World) (hv : v ∈ W.atDay n) :
      -(1+B) ≤ portfolioProfit (fun _ => P n) eval (H n) v 0 := by
    have a := risk v hv
    rw [accounting] at a
    change -(1+B) ≤ portfolioProfit P eval (H n) v n
    linarith
  exact ⟨floor w hw, center.bound (H n) (by positivity) floor w hw⟩

/-- A finite bootstrap. The price changes are tested in the units of the
world set *before* the next evidence arrives. -/
theorem overnight_bound (variation : VariationAt W eval P m V)
    (center : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (small : (K + 1) * (1 + B) * V ≤ B)
    (H : Trader Φ R) (late : ∀ i < m, H i = 0)
    (risk : ∀ j ≤ n, ∀ w ∈ W.atDay j, -1 ≤ worldProfit P eval (rebalance H) w j)
    (live : (W.atDay n).Nonempty) :
    ∑ i ∈ Finset.range n, |tick P i (H i)| ≤ B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have early (j : ℕ) (hj : j < m) : |tick P j (H j)| = 0 := by rw [late j hj]; simp
    by_cases hn : n < m
    · rw [Finset.sum_eq_zero (fun i hi => early i ((Finset.mem_range.mp hi).trans hn))]
      exact hb
    rw [← Finset.sum_range_add_sum_Ico _ (le_of_not_gt hn),
      Finset.sum_eq_zero (fun i hi => early i (Finset.mem_range.mp hi)), zero_add]
    refine le_trans (variation.scaled (le_of_not_gt hn) live H (by positivity) ?_) small
    intro i hi
    obtain ⟨mi, lt⟩ := Finset.mem_Ico.mp hi
    have prev := ih i lt (fun j hj => risk j (hj.trans lt.le)) (live.mono (W.anti lt.le))
    have cash := (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans prev)
    have marks := mark_bounds H (risk i lt.le) (center i mi) hb cash
    intro w hw v hv
    have a := (marks w hw).2
    have b := (marks v hv).1
    rw [profit_value] at a b
    linarith

/-- Turn a daily bound into a bound for any length of trading. Only the
price path and a one-day inequality are needed to check the assumptions. -/
theorem wealth_of_variation (variation : VariationAt W eval P m V)
    (center : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (small : (K + 1) * (1 + B) * V ≤ B) :
    WealthAt W eval P m (K + (K+1)*B) := by
  intro T late n risk w hw
  rcases lt_or_ge n m with early | hn
  · rw [quiet late early]
    positivity
  let H := holdings T
  have eq : rebalance H = T := rebalance_holdings T
  rw [← eq] at risk ⊢
  have cap := overnight_bound variation center hk hb small H (holdings_quiet late) risk ⟨w, hw⟩
  have cash := (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans cap)
  have mark := (mark_bounds H (risk n le_rfl) (center n hn) hb cash w hw).2
  rw [accounting]
  linarith

/-- The optimal tail bound on cumulative upside agrees with the optimal
tail bound on one-day upside, to arbitrary precision. -/
theorem eventual_wealth [Archimedean R] (finite : FiniteVariation W eval P)
    (center : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K)
    (hk : 0 ≤ K) {δ : R} (pos : 0 < δ) : ∃ s ≥ m, WealthAt W eval P s (K + δ) := by
  let B := δ / (K+1)
  have hb : 0 < B := by unfold B; positivity
  let ε := B / ((K+1)*(1+B))
  obtain ⟨s, hs, h⟩ := finite.small m (show 0 < ε by unfold ε; positivity)
  have small : (K+1)*(1+B)*ε ≤ B := (mul_div_cancel₀ B (by positivity : (K+1)*(1+B) ≠ 0)).le
  have a := wealth_of_variation h (fun i hi => center i (hs.trans hi)) hk hb.le small
  refine ⟨s, hs, ?_⟩
  rwa [show (K+1)*B = δ from mul_div_cancel₀ δ (by positivity : K+1 ≠ 0)] at a

theorem WealthAt.protects {m : ℕ} {K : R}
    (bound : WealthAt W eval P m K)
    (localCap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ) :
    IsLogicalInductorStream W eval Set.univ P := by
  have cap : TailBound W eval (fun _ => Set.univ) P :=
    ⟨m, max 1 K, le_max_left .., fun T _ late n risk w hw =>
      (bound T late n risk w hw).trans (le_max_right ..)⟩
  exact fun T _ =>
    li_of_local_tail (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) localCap cap T
      (fun _ => trivial)

/-- With no payoff restrictions there is exactly one additional obstruction.
It is local, independent of prices, and has to be checked even on early dates. -/
theorem unrestricted_iff [Archimedean R] :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Depth W eval P ∧
        FiniteVariation W eval P := by
  constructor
  · intro li
    exact ⟨finiteUpside_of_li (allowed := fun _ => Set.univ) (fun _ => trivial)
      (fun T _ => li T trivial), depth_of_li li, variation_of_li li⟩
  rintro ⟨localCap, ⟨m, K, hk, deep⟩, finite⟩
  obtain ⟨s, _, cap⟩ := eventual_wealth finite deep (zero_le_one.trans hk) zero_lt_one
  exact cap.protects localCap

/-- **Classification of unrestricted logical induction.** With each claim
bounded separately, arbitrary trading schedules are harmless exactly when
both the one-day asymmetry and the variation in changing directions are
eventually uniformly bounded.

There is no finiteness, countability, computability, or survival assumption.
The price field may be the rationals. -/
theorem all_traders_iff [Archimedean R]
    (bounded : ∀ φ, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w φ| ≤ b) :
    IsLogicalInductorStream W eval Set.univ P ↔ Depth W eval P ∧ FiniteVariation W eval P := by
  rw [unrestricted_iff, and_iff_right (fun n => finiteUpside_of_initial bounded n)]

/-- At fixed prices variation vanishes. -/
theorem fixed_iff [Archimedean R]
    (bounded : ∀ φ, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w φ| ≤ b) (p : Φ → R) :
    IsLogicalInductorStream W eval Set.univ (fun _ => p) ↔
      ∃ m : ℕ, ∃ K : R, ∀ n ≥ m, Centered (W.atDay n) eval p K := by
  constructor
  · intro li
    obtain ⟨m, K, _, h⟩ := depth_of_li li
    exact ⟨m, K, h⟩
  rintro ⟨_, _, h⟩
  exact li_of_eventually_centered bounded h

/-- For fixed evidence any safe path has a safe *constant* replacement.
The statement also holds when individual claims are unbounded. -/
theorem static_exists_iff [Archimedean R] (s : Set World) (eval : World → Φ → R) :
    (∃ P, IsLogicalInductorStream (.const s) eval Set.univ P) ↔
      ∃ p K, Centered s eval p K := by
  constructor
  · rintro ⟨P, li⟩
    obtain ⟨m, K, _, h⟩ := depth_of_li li
    exact ⟨P m, K, h m le_rfl⟩
  rintro ⟨p, _, h⟩
  exact ⟨fun _ => p, li_of_centered h⟩

end Rati.LogicalInduction.Universal
