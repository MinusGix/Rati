/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDepth

/-!
# Settlement and the price of a finite sequence of orders

Suppose there is a reference quote `A` for every allowed order. On sufficiently late
evidence the order's payoff is uniformly close to its value at `A`. No common
settlement date or surviving world is needed.

A finite sequence of orders may carry large offsetting risks. Measure its size
by its largest *cumulative* absolute profit at `A` over dates and plausible worlds.
If a market uniformly bounds the gains of traders with unit risk on some tail,
then its cumulative charge on every late unit-size sequence must approach the
reference charge uniformly. Otherwise stop at the first discrepancy, reverse all
orders if necessary, wait for settlement, and repeat with the same capital.

All schedules are chosen after the market is fixed. On each day the only
restrictions are membership in a given set of portfolios, permitting silence,
reversal and contraction. In particular, sums of simultaneous orders need not
be allowed.
-/

namespace Rati.LogicalInduction.Exposure

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Local restrictions on each day's portfolio. No closure under addition is assumed. -/
structure Rules (Φ R : Type*) [Field R] [LinearOrder R] where
  orders : ℕ → Set (Portfolio Φ R)
  zero : ∀ n, 0 ∈ orders n
  neg : ∀ n, ∀ q ∈ orders n, -q ∈ orders n
  scale : ∀ n, ∀ q ∈ orders n, ∀ c : R, 0 ≤ c → c ≤ 1 → c • q ∈ orders n

/-- All schedules obeying the local restrictions. -/
def Rules.traders (K : Rules Φ R) : Set (Trader Φ R) := {T | ∀ n, T n ∈ K.orders n}

/-- Every individual order converges in payoff, uniformly over surviving models.
The date can depend on the order, its trade date and the tolerance. -/
def Settles (W : WorldStream World) (v : World → Φ → R)
    (K : Rules Φ R) (A : Market Φ R) : Prop :=
  ∀ n, ∀ q ∈ K.orders n, ∀ ε : R, 0 < ε →
    ∃ m, ∀ w ∈ W.atDay m, |portfolioProfit A v q w n| ≤ ε

/-- Gain at `P` minus gain at `Q` for trading the same schedule. World-independent. -/
def difference (P Q : Market Φ R) (T : Trader Φ R) (N : ℕ) : R :=
  ∑ n ∈ Finset.range (N + 1), portfolioProfit P Q (T n) n n

/-- One finite-window test, measuring risk in the reference market. -/
def Close (W : WorldStream World) (v : World → Φ → R)
    (K : Rules Φ R) (A P Q : Market Φ R) (s : ℕ) (δ : R) : Prop :=
  ∀ T ∈ K.traders, (∀ n < s, T n = 0) → ∀ N, (W.atDay N).Nonempty →
    (∀ i ≤ N, ∀ w ∈ W.atDay i, |worldProfit A v T w i| ≤ 1) →
    |difference P Q T N| ≤ δ

/-- The price error vanishes on late sequences with unit-size reference profit. -/
def Stable (W : WorldStream World) (v : World → Φ → R)
    (K : Rules Φ R) (A P : Market Φ R) : Prop :=
  ∀ δ : R, 0 < δ → ∃ s, Close W v K A P A s δ

/-- A uniform finite-horizon risk bound on trades started at or after `s`. -/
def Cap (W : WorldStream World) (v : World → Φ → R)
    (K : Rules Φ R) (P : Market Φ R) (s : ℕ) (C : R) : Prop :=
  ∀ T ∈ K.traders, (∀ n < s, T n = 0) → ∀ N,
    (∀ i ≤ N, ∀ w ∈ W.atDay i, -1 ≤ worldProfit P v T w i) →
    ∀ w ∈ W.atDay N, worldProfit P v T w N ≤ C

variable {W : WorldStream World} {v : World → Φ → R}
    {K : Rules Φ R} {A P Q : Market Φ R} {s N : ℕ} {δ C : R} {T : Trader Φ R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem difference_eq (v : World → Φ → R) (w : World) :
    difference P Q T N = worldProfit P v T w N - worldProfit Q v T w N := by
  unfold difference worldProfit dayProfit
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [portfolioProfit_eq_sub]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem difference_smul (c : R) :
    difference P Q (fun n => c • T n) N = c * difference P Q T N := by
  simp only [difference, portfolioProfit_smul, Finset.mul_sum]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem difference_neg :
    difference P Q (fun n => -T n) N = -difference P Q T N := by
  simp only [difference, portfolioProfit_neg, Finset.sum_neg_distrib]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem difference_comm :
    difference P Q T N = -difference Q P T N := by
  rw [difference_eq P N, difference_eq P N]
  ring

/-- Scale a unit risk bound to any risk at least one. -/
theorem Cap.scaled (h : Cap W v K P s C) {a : R} (ha : 1 ≤ a)
    (hk : T ∈ K.traders) (silent : ∀ n < s, T n = 0)
    (risk : ∀ i ≤ N, ∀ w ∈ W.atDay i, -a ≤ worldProfit P v T w i)
    {w : World} (hw : w ∈ W.atDay N) :
    worldProfit P v T w N ≤ a * C := by
  have hp : 0 < a := lt_of_lt_of_le zero_lt_one ha
  apply (inv_mul_le_iff₀ hp).mp
  rw [← worldProfit_smul]
  refine h _ (fun n => K.scale n _ (hk n) _ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ ha))
    (fun n hn => by simp [silent n hn]) N ?_ w hw
  intro i hi u hu
  rw [worldProfit_smul, le_inv_mul_iff₀ hp]
  simpa using risk i hi u hu

/-- All finite plans settle, even when their individual orders have different deadlines. -/
theorem Settles.finite (h : Settles W v K A) (hk : T ∈ K.traders)
    (N : ℕ) {ε : R} (hε : 0 < ε) :
    ∃ m, ∀ w ∈ W.atDay m, |worldProfit A v T w N| ≤ ε := by
  induction N generalizing ε with
  | zero => simpa only [worldProfit_zero, dayProfit] using h 0 _ (hk 0) _ hε
  | succ N ih =>
    obtain ⟨i, hi⟩ := ih (half_pos hε)
    obtain ⟨j, hj⟩ := h (N+1) _ (hk _) _ (half_pos hε)
    refine ⟨max i j, fun w hw => ?_⟩
    rw [worldProfit_succ]
    exact (abs_add_le _ _).trans ((add_le_add (hi w (W.anti (le_max_left _ _) hw))
      (hj w (W.anti (le_max_right _ _) hw))).trans (add_halves ε).le)

/-- A finite plan risking at most `r` at any time and guaranteeing `g` from its
last day onwards. Its last orders may occur strictly before the guarantee. -/
private def Win (W : WorldStream World) (v : World → Φ → R)
    (K : Rules Φ R) (P : Market Φ R) (s : ℕ) (r g : R) : Prop :=
  ∃ T ∈ K.traders, (∀ i < s, T i = 0) ∧
    (∀ i, ∀ w ∈ W.atDay i, -r ≤ worldProfit P v T w i) ∧
    ∃ j ≥ s, (∀ i > j, T i = 0) ∧
      ∀ i ≥ j, ∀ w ∈ W.atDay i, g ≤ worldProfit P v T w i

/-- Once a winning plan has paid, the same capital suffices for a new one. -/
private theorem repeat_win {r g : R} (hr : 0 ≤ r) (hg : 0 ≤ g)
    (win : ∀ t, Win W v K P t r g) (k : ℕ) :
    Win W v K P s r (k * g) := by
  induction k with
  | zero =>
    exact ⟨0, fun i => K.zero i, fun _ _ => rfl,
      fun i w _ => by simp [worldProfit, dayProfit, hr],
      s, le_rfl, fun _ _ => rfl, fun i _ w _ => by simp [worldProfit, dayProfit]⟩
  | succ k ih =>
    obtain ⟨T, ht, idlet, riskt, m, sm, stopt, gt⟩ := ih
    obtain ⟨U, hu, idleu, risku, n, mn, stopu, gu⟩ := win (m+1)
    refine ⟨fun i => T i + U i, ?_, ?_, ?_, n, by omega, ?_, ?_⟩
    · intro i
      by_cases h : i ≤ m
      · simpa only [idleu i (by omega), add_zero] using ht i
      · simpa only [stopt i (by omega), zero_add] using hu i
    · intro i hi
      simp only [idlet i hi, idleu i (by omega), zero_add]
    · intro i w hw
      rw [worldProfit_add]
      by_cases h : i ≤ m
      · rw [Universal.quiet idleu (by omega : i < m + 1), add_zero]
        exact riskt i w hw
      · exact le_add_of_nonneg_of_le ((by positivity : 0 ≤ (k : R) * g).trans
          (gt i (by omega) w hw)) (risku i w hw)
    · intro i hi
      simp only [stopt i (by omega), stopu i hi, zero_add]
    · intro i hi w hw
      rw [worldProfit_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (gt i (by omega) w hw) (gu i hi w hw)

/-- A positive price discrepancy at the first crossing funds one winning plan.
Trading stops at the crossing. Waiting is free. -/
private theorem win_of_cross (st : Settles W v K A) (pos : 0 < δ)
    (hk : T ∈ K.traders) (idle : ∀ i < s, T i = 0)
    (unit : ∀ i ≤ N, ∀ w ∈ W.atDay i, |worldProfit A v T w i| ≤ 1)
    (before : ∀ i < N, |difference P A T i| ≤ δ)
    (cross : δ < difference P A T N) :
    Win W v K P s (1+δ) (δ/2) := by
  obtain ⟨m, hm⟩ := st.finite hk N (half_pos pos)
  let U : Trader Φ R := fun i => if i ≤ N then T i else 0
  have stop : ∀ i > N, U i = 0 := fun i hi => ite_eq_right (not_le.mpr hi)
  have current (i : ℕ) (w : World) :
      worldProfit P v U w i =
      worldProfit A v T w (min i N) + difference P A T (min i N) := by
    unfold U
    rw [Universal.stopped, difference_eq v w]
    ring
  refine ⟨U, ?_, fun i hi => by simp [U, idle i hi], ?_,
    max s (max N m), le_max_left _ _, fun i hi => stop i (by omega), ?_⟩
  · intro i
    unfold U
    split
    · exact hk i
    · exact K.zero i
  · intro i w hw
    rw [current i w, neg_add]
    refine add_le_add (abs_le.mp (unit _ (min_le_right i N) w
      (W.anti (min_le_left i N) hw))).1 ?_
    rcases (min_le_right i N).eq_or_lt with eq | lt
    · rw [eq]
      linarith
    · exact (abs_le.mp (before _ lt)).1
  · intro i hi w hw
    rw [current i w, min_eq_right (by omega : N ≤ i)]
    linarith [(abs_le.mp (hm w (W.anti (by omega : m ≤ i) hw))).1]

/-- A first negative discrepancy works just as well by reversing all orders. -/
private theorem win_of_failure (st : Settles W v K A) (pos : 0 < δ)
    (bad : ¬ Close W v K A P A s δ) :
    (W.atDay s).Nonempty ∧ Win W v K P s (1+δ) (δ/2) := by
  classical
  unfold Close at bad
  push Not at bad
  obtain ⟨T, hk, idle, N, live, bound, gap⟩ := bad
  have sN : s ≤ N := by
    by_contra! h
    obtain ⟨w, _⟩ := live
    rw [difference_eq v w, Universal.quiet idle h, Universal.quiet idle h,
      sub_self, abs_zero] at gap
    exact gap.not_ge pos.le
  refine ⟨live.mono (W.anti sN), ?_⟩
  have ex : ∃ n, δ < |difference P A T n| := ⟨N, gap⟩
  let n := Nat.find ex
  have first : ∀ i < n, |difference P A T i| ≤ δ :=
    fun _ hi => le_of_not_gt (Nat.find_min ex hi)
  have size : ∀ i ≤ n, ∀ w ∈ W.atDay i, |worldProfit A v T w i| ≤ 1 :=
    fun i hi => bound i (hi.trans (Nat.find_min' ex gap))
  by_cases h : δ < difference P A T n
  · exact win_of_cross st pos hk idle size first h
  · refine win_of_cross st pos (T := fun i => -T i) (N := n)
      (fun i => K.neg i _ (hk i)) (fun i hi => by simp [idle i hi]) ?_ ?_ ?_
    · intro i hi w hw
      have e : worldProfit A v (fun j => -T j) w i = -worldProfit A v T w i := by
        simp only [worldProfit, dayProfit, portfolioProfit_neg, Finset.sum_neg_distrib]
      rw [e, abs_neg]
      exact size i hi w hw
    · intro i hi
      rw [difference_neg, abs_neg]
      exact first i hi
    · rw [difference_neg]
      by_contra! low
      exact (Nat.find_spec ex).not_ge (abs_le.mpr ⟨by linarith, le_of_not_gt h⟩)

/-- Safe finite-window profits force uniform agreement with future settlement
prices on late bounded positions. This step uses only finitely many trades. -/
theorem stable_of_cap [Archimedean R] (st : Settles W v K A) (cap : Cap W v K P s C) :
    Stable W v K A P := by
  intro δ pos
  by_contra! bad
  have all := fun t => win_of_failure st pos (bad t)
  obtain ⟨k, hk⟩ := Archimedean.arch ((1+δ)*C) (half_pos pos)
  rw [nsmul_eq_mul] at hk
  obtain ⟨T, hT, idle, risk, j, _, _, gain⟩ := repeat_win (s := s)
    (show 0 ≤ 1+δ by linarith) (half_pos pos).le (fun t => (all t).2) (k+1)
  obtain ⟨w, hw⟩ := (all j).1
  have gt := gain j le_rfl w hw
  rw [Nat.cast_succ, add_mul, one_mul] at gt
  have lim := cap.scaled (show 1 ≤ 1+δ by linarith) hT idle (fun i _ => risk i) hw
  linarith

end Rati.LogicalInduction.Exposure
