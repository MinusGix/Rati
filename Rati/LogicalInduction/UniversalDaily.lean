/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalComparison

/-!
# The cost of adding one unit of spread per day

Uniform contraction of portfolio ranges is precisely what bounds
the spread of a cumulative position built from unit-spread orders
on successive days. In one direction split the position into its
last block and the older part. In the other direction keep buying
the same portfolio throughout a block.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {K B V d : R} {L m n t : ℕ} {T : Trader Φ R}

def UnitOrders (W : WorldStream World) (eval : World → Φ → R) (T : Trader Φ R) :=
  ∀ i, Spread (W.atDay i) eval (T i) 1

def Inventory (W : WorldStream World) (eval : World → Φ → R) :=
  ∃ B : R, 0 < B ∧ ∀ T : Trader Φ R, UnitOrders W eval T →
    ∀ n, Spread (W.atDay n) eval (holdings T n) B

theorem UnitOrders.recent (orders : UnitOrders W eval T) (m n : ℕ) :
    Spread (W.atDay n) eval (∑ i ∈ Ico m (n+1), T i) ((↑(n+1-m : ℕ)) : R) := by
  intro w hw v hv
  rw [value_finset_sum, value_finset_sum, ← sum_sub_distrib]
  have cap (i) (hi : i ∈ Ico m (n+1)) :
      value (eval w) (T i) - value (eval v) (T i) ≤ 1 :=
    (orders i).mono (W.anti (Nat.le_of_lt_succ (mem_Ico.mp hi).2)) w hw v hv
  simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] using sum_le_sum cap

theorem Spread.contract {q : Portfolio Φ R} (wide : Spread (W.atDay m) eval q B)
    (pos : 0 < B) (step : ∀ f, Spread (W.atDay m) eval f 1 → Spread (W.atDay n) eval f d) :
    Spread (W.atDay n) eval q (B * d) := by
  simpa only [smul_inv_smul₀ pos.ne'] using (step _ (wide.normalize pos)).smul B pos.le

/-- No rate is charged for the initial segment. The bound includes
all orders starting from day zero. -/
theorem Contracts.inventory (h : Contracts W eval) : Inventory W eval := by
  obtain ⟨d, t, step⟩ := h
  let L := d + 1
  have positive : 0 < L := Nat.succ_pos _
  have half (n) (hn : t ≤ n) (q) (wide : Spread (W.atDay n) eval q 1) :
      Spread (W.atDay (n + L)) eval q (1/2) :=
    (step n hn q wide).mono (W.anti (Nat.le_succ _))
  let b := t + L + 1
  let B : R := 2 * b
  have bp : 0 < B := by unfold B b; positivity
  have cap : (L : R) ≤ b := Nat.cast_le.mpr (by unfold b; omega)
  refine ⟨B, bp, fun T daily n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n b with early | late
    · have first : Spread (W.atDay n) eval (holdings T n) (↑(n+1 : ℕ) : R) := by
        simpa only [Nat.sub_zero, Nat.Ico_zero_eq_range, holdings] using daily.recent 0 n
      exact fun w hw v hv => (first w hw v hv).trans
        ((Nat.cast_le.mpr early).trans (by unfold B; linarith))
    let i := n - L
    have lt : i < n := by unfold i; unfold b at late; omega
    have past : t ≤ i := by unfold i; unfold b at late; omega
    have eq : i + L = n := by unfold i; unfold b at late; omega
    have old := (ih i lt).contract bp (half i past)
    rw [eq] at old
    have joined := old.add (daily.recent (i+1) n)
    rw [holdings, sum_range_add_sum_Ico _ (Nat.succ_le_succ lt.le),
      show n+1-(i+1) = L by omega] at joined
    exact fun w hw v hv => (joined w hw v hv).trans (by unfold B; linarith)


/-- Uniform funding means the lower bound is independent of
the sequence of orders and the horizon. -/
def DailyFunding (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) :=
  ∃ m : ℕ, ∃ B : R, 0 < B ∧ ∀ T : Trader Φ R, (∀ i < m, T i = 0) → UnitOrders W eval T →
    ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit P eval T w n

theorem inventory_of_funding (fund : DailyFunding W eval P) :
    ∃ m : ℕ, ∃ B : R, 0 < B ∧ ∀ T : Trader Φ R, (∀ i < m, T i = 0) → UnitOrders W eval T →
      ∀ n, Spread (W.atDay n) eval (holdings T n) B := by
  obtain ⟨m, B, bp, floor⟩ := fund
  refine ⟨m, B+B, add_pos bp bp, fun T late daily n w hw v hv => ?_⟩
  have contra := floor (fun i => -T i) (fun i hi => by simp [late i hi])
    (fun i => (daily i).neg) n w hw
  have low := floor T late daily n v hv
  simp only [worldProfit, dayProfit, portfolioProfit_neg, sum_neg_distrib] at contra
  change -B ≤ -worldProfit P eval T w n at contra
  have book (u : World) :
      worldProfit P eval T u n = (∑ i ∈ range n, tick P i (holdings T i)) +
        (value (eval u) (holdings T n) - value (P n) (holdings T n)) := by
    rw [← profit_value, ← accounting, rebalance_holdings]
  rw [book] at contra low
  linarith

theorem contracts_of_inventory [Archimedean R]
    (cap : ∀ T : Trader Φ R, (∀ i < m, T i = 0) → UnitOrders W eval T →
      ∀ n, Spread (W.atDay n) eval (holdings T n) B) :
    Contracts W eval := by
  obtain ⟨L, gt⟩ := exists_nat_gt (2 * |B|)
  refine ⟨L, m, fun i late q wide w hw v hv => ?_⟩
  let T : Trader Φ R := fun k => if k ∈ Ico i (i+L) then q else 0
  have idle (k) (early : k < m) : T k = 0 :=
    ite_eq_right fun mem => (early.trans_le late).not_ge (mem_Ico.mp mem).1
  have daily : UnitOrders W eval T := by
    intro k
    unfold T
    split
    · next mem => exact wide.mono (W.anti (mem_Ico.mp mem).1)
    intro _ _ _ _
    simp
  have many : holdings T (i+L) = (L : R) • q := by
    have sub : Ico i (i+L) ⊆ range (i+L+1) :=
      fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans (Nat.lt_succ_self _))
    rw [holdings, ← sum_subset sub (fun k _ miss => show T k = 0 from ite_eq_right miss)]
    rw [sum_congr rfl (g := fun _ => q) (fun k mem => ite_eq_left mem : ∀ k ∈ Ico i (i+L),
      T k = q)]
    ext j
    simp [Nat.card_Ico, nsmul_eq_mul]
  have risk := cap T idle daily _ w hw v hv
  rw [many, value_smul, value_smul, ← mul_sub] at risk
  have pos : (0 : R) < L := lt_of_le_of_lt (by positivity) gt
  exact le_of_mul_le_mul_left (risk.trans (by linarith [le_abs_self B])) pos

theorem inventory_iff [Archimedean R] :
    Inventory W eval ↔ Contracts W eval := by
  refine ⟨?_, Contracts.inventory⟩
  rintro ⟨B, _, bound⟩
  exact contracts_of_inventory (m := 0) (fun T _ => bound T)


theorem Contracts.funding_of_variation (h : Contracts W eval)
    (finite : FiniteVariation W eval P) {a : ℕ}
    (floor : ∀ n ≥ a, ∀ q d, 0 ≤ d → Spread (W.atDay n) eval q d →
      ∀ w ∈ W.atDay n, -d ≤ value (eval w) q - value (P n) q) :
    DailyFunding W eval P := by
  obtain ⟨B, bp, cap⟩ := h.inventory
  obtain ⟨b, V, vary⟩ := finite
  let m := max a b
  refine ⟨m, B + B * |V|, by positivity, fun T late daily n w hw => ?_⟩
  rcases lt_or_ge n m with early | le
  · rw [quiet late early]
    exact neg_nonpos.mpr (by positivity)
  have mark := floor n ((le_max_left ..).trans le) _ _ bp.le (cap T daily n) w hw
  have run := (vary.later (le_max_right a b)).scaled le ⟨w, hw⟩ (holdings T) bp
    (fun i _ => cap T daily i)
  have move : -(B * |V|) ≤ ∑ i ∈ Ico m n, tick P i (holdings T i) :=
    (abs_le.mp ((abs_sum_le_sum_abs ..).trans (run.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) bp.le)))).1
  have eq := accounting P eval (holdings T) w n
  have quietSum : ∑ i ∈ range m, tick P i (holdings T i) = 0 :=
    sum_eq_zero fun i hi => by rw [holdings_quiet late i (mem_range.mp hi)]; simp
  rw [rebalance_holdings, ← sum_range_add_sum_Ico _ le, quietSum,
    zero_add, profit_value] at eq
  linarith only [move, mark, eq]

theorem Contracts.funding [Archimedean R] (h : Contracts W eval)
    (safe : IsLogicalInductorStream W eval Set.univ P) : DailyFunding W eval P := by
  obtain ⟨_, ⟨a, _, _, deep⟩, finite⟩ := unrestricted_iff.mp safe
  exact h.funding_of_variation finite (a := a) fun n hn _ _ nn width w hw =>
    (abs_le.mp ((deep n hn).abs_le_spread width nn w hw)).1

/-- With an unrestricted safe reference, a uniform funding bound
for arbitrary sequences of daily unit orders characterizes contraction. -/
theorem dailyFunding_iff [Archimedean R] (safe : IsLogicalInductorStream W eval Set.univ P) :
    DailyFunding W eval P ↔ Contracts W eval := by
  refine ⟨fun fund => ?_, fun h => h.funding safe⟩
  obtain ⟨_, _, _, cap⟩ := inventory_of_funding fund
  exact contracts_of_inventory cap

end Rati.LogicalInduction.Universal
