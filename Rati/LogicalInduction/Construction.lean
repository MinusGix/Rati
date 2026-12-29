/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Market

/-!
# Construction of a Logical Inductor (`arXiv:1609.03543` §5)

This module formalizes the complete algebraic architecture of Section 5 of Garrabrant et al.
(`arXiv:1609.03543`), cleanly decoupled from the topological fixed-point oracle (so it works over
any Archimedean ordered field `R` like `ℚ` and can be instantiated either with Brouwer's Fixed
Point Theorem or with constructive / online-learning approximate fixed-point oracles):

1. **§5.1 `MarketMaker` (`fixedPoint_nonpos_profit`, `marketMaker_not_exploits`, `lem:fpl`,
   `lem:mm`)**:
   * Any fixed point `V` of the projected price-adjustment map `φ ↦ max 0 (min 1 (V φ + port φ))`
     guarantees non-positive profit in every `[0, 1]`-valued world.
   * Any market satisfying `dayProfit P eval T w n ≤ (1 / 2) ^ (n + 1)` caps cumulative profit
     strictly below `1` and cannot be exploited by `T` relative to any `WorldStream`.
2. **§5.2 `Budgeter` (`IsBudgeted`, `budgeter_preserves_exploits`, `lem:budgeter`)**:
   * Formalizes the three core properties of `Budgeter`: exact preservation when strictly above
     `-b`, universal lower bound `-b`, and preservation of exploitation for some integer budget
     `b + 1`.
3. **§5.3 `TradingFirm` Dominance (`shiftTrader_exploits`, `tradingFirm_dominance`, `lem:tfdom`)**:
   * Proves the exact geometric budget-loss bound `∑_{b ≤ m} (b + 1) / 2^(b + 1) < 2`,
     `shiftTrader_exploits`, and `tradingFirm_dominance`: if any enumerated trader exploits `P`,
     then the geometrically weighted `TradingFirm` supertrader exploits `P`.
4. **§5.4 Main Theorem (`lia_is_logical_inductor`, `thm:lia`)**:
   * Any market satisfying the `MarketMaker` bound against `TradingFirm` satisfies
     `IsLogicalInductorStream W eval 𝒯 P`.
-/

namespace Rati.LogicalInduction.Construction

open Rati.Math

variable {Φ World R : Type*}

/-! ### §5.1 Fixed Point Lemma (`lem:fpl`) & `MarketMaker` Inexploitability (`lem:mm`) -/

section MarketMaker

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Fixed Point Lemma — Algebraic Core (`lem:fpl`, `arXiv:1609.03543`)**:
If `V : Φ → R` is a `[0, 1]`-valued fixed point of the projected price-adjustment map
`φ ↦ max 0 (min 1 (V φ + port φ))`, then in every `[0, 1]`-valued world `eval w`, the portfolio
`port` earns non-positive profit (`≤ 0`). -/
theorem fixedPoint_nonpos_profit (eval : World → Φ → R) (V : Φ → R)
    (port : Portfolio Φ R) (w : World) (n : ℕ)
    (hV : ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1)
    (hfix : ∀ φ, V φ = max 0 (min 1 (V φ + port φ)))
    (hw : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    portfolioProfit (fun _ => V) eval port w n ≤ 0 := by
  unfold portfolioProfit Finsupp.sum
  refine Finset.sum_nonpos fun φ _ => ?_
  dsimp only
  rcases lt_trichotomy (port φ) 0 with hneg | hzero | hpos
  · have hV0 : V φ = 0 := by
      by_contra hne
      have hposV : 0 < V φ := lt_of_le_of_ne (hV φ).1 (Ne.symm hne)
      have hlt : V φ + port φ < V φ := by linarith
      have hmin : min 1 (V φ + port φ) < V φ := lt_of_le_of_lt (min_le_right _ _) hlt
      have hmax : max 0 (min 1 (V φ + port φ)) < V φ := max_lt hposV hmin
      linarith [hfix φ]
    rw [hV0, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le (hw φ).1
  · simp [hzero]
  · have hV1 : V φ = 1 := by
      by_contra hne
      have hlt1 : V φ < 1 := lt_of_le_of_ne (hV φ).2 hne
      have hgt : V φ < V φ + port φ := by linarith
      have hmin : V φ < min 1 (V φ + port φ) := lt_min hlt1 hgt
      have hmax : V φ < max 0 (min 1 (V φ + port φ)) := lt_of_lt_of_le hmin (le_max_right _ _)
      linarith [hfix φ]
    rw [hV1]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr (hw φ).2)

/-- The cumulative bound through N only requires checks through N. -/
theorem marketMaker_prefix_lt_one {W : WorldStream World} {eval : World → Φ → R}
    {P : Market Φ R} {T : Trader Φ R} (N : ℕ)
    (hMM : ∀ n ≤ N, ∀ w ∈ W.atDay n, dayProfit P eval T w n ≤ (1 / 2 : R) ^ (n + 1))
    {w : World} (hw : w ∈ W.atDay N) :
    worldProfit P eval T w N < 1 := by
  have hsum : worldProfit P eval T w N ≤ ∑ n ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (n + 1) := by
    unfold worldProfit
    refine Finset.sum_le_sum fun n hn => ?_
    have hle : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact hMM n hle w (W.anti hle hw)
  rw [sum_half_pow_succ] at hsum
  have hpow : (0 : R) < ((1 / 2 : R)) ^ (N + 1) := pow_pos (by norm_num) _
  linarith

/-- **MarketMaker Inexploitability (`lem:mm`, `arXiv:1609.03543`)**:
If on every day `n`, `P` ensures `dayProfit P eval T w n ≤ (1/2)^(n+1)` across all worlds
`w ∈ W.atDay n`, then `worldProfit P eval T w N < 1` for all `N` and all `w ∈ W.atDay N`;
consequently, `T` cannot exploit `P` relative to `W`. -/
theorem marketMaker_profit_lt_one {W : WorldStream World} {eval : World → Φ → R}
    {P : Market Φ R} {T : Trader Φ R}
    (hMM : ∀ n, ∀ w ∈ W.atDay n, dayProfit P eval T w n ≤ ((1 / 2 : R)) ^ (n + 1))
    (N : ℕ) {w : World} (hw : w ∈ W.atDay N) :
    worldProfit P eval T w N < 1 :=
  marketMaker_prefix_lt_one N (fun n _ => hMM n) hw

theorem marketMaker_not_exploits {W : WorldStream World} {eval : World → Φ → R}
    {P : Market Φ R} {T : Trader Φ R}
    (hMM : ∀ n, ∀ w ∈ W.atDay n, dayProfit P eval T w n ≤ ((1 / 2 : R)) ^ (n + 1)) :
    ¬ ExploitsStream W eval P T := by
  intro ⟨_, hhi⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi 1
  exact not_lt_of_ge (marketMaker_profit_lt_one hMM N hw).le hgt

end MarketMaker

/-! ### §5.2–5.4 `Budgeter`, `TradingFirm`, & `LIA` (`lem:budgeter`, `lem:tfdom`, `thm:lia`) -/

section TradingFirm

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Linear Domination Preserves Exploitation**: If `S`'s cumulative profit always dominates
`c₁ * worldProfit T - c₂` (with `c₁ > 0`), and `T` exploits `P` relative to `W`, then `S` also
exploits `P` relative to `W`. -/
theorem exploitsStream_of_linear_dom {W : WorldStream World} {eval : World → Φ → R}
    {P : Market Φ R} {T S : Trader Φ R} {c₁ c₂ : R} (hc₁ : 0 < c₁)
    (hdom : ∀ N, ∀ w ∈ W.atDay N,
      c₁ * worldProfit P eval T w N - c₂ ≤ worldProfit P eval S w N)
    (hT : ExploitsStream W eval P T) :
    ExploitsStream W eval P S := by
  rcases hT with ⟨⟨B, hB⟩, hhi⟩
  constructor
  · refine ⟨c₁ * B + c₂, fun N w hw => ?_⟩
    have h1 := hdom N w hw
    have h2 : c₁ * (-B) ≤ c₁ * worldProfit P eval T w N :=
      mul_le_mul_of_nonneg_left (hB N w hw) hc₁.le
    linarith
  · intro M
    obtain ⟨N, w, hw, hgt⟩ := hhi ((M + c₂) / c₁)
    refine ⟨N, w, hw, ?_⟩
    have h1 := hdom N w hw
    have h2 : M + c₂ < c₁ * worldProfit P eval T w N := by
      have h := (div_lt_iff₀ hc₁).mp hgt
      linarith
    linarith

/-- **Shifting Preserves Exploitation**: If `T` exploits `P` relative to `W` and each early day
`i < k` has `dayProfit P eval T w i ≤ C` on `W.atDay 0` (with `0 ≤ C`), then `shiftTrader k T`
exploits `P` relative to `W`. -/
theorem shiftTrader_exploits {W : WorldStream World} {eval : World → Φ → R}
    {P : Market Φ R} {T : Trader Φ R} (k : ℕ) {C : R} (hC0 : 0 ≤ C)
    (hearly : ∀ i < k, ∀ w ∈ W.atDay 0, dayProfit P eval T w i ≤ C)
    (hT : ExploitsStream W eval P T) :
    ExploitsStream W eval P (shiftTrader k T) := by
  refine exploitsStream_of_linear_dom (c₁ := 1) (c₂ := (k : R) * C) zero_lt_one ?_ hT
  intro N w hw
  have hw0 : w ∈ W.atDay 0 := W.anti (Nat.zero_le N) hw
  by_cases hk : k ≤ N
  · rw [one_mul, worldProfit_shiftTrader_eq_sub P eval k T w hk]
    have hsum : ∑ i ∈ Finset.range k, dayProfit P eval T w i ≤ (k : R) * C := by
      calc
        ∑ i ∈ Finset.range k, dayProfit P eval T w i
            ≤ ∑ _i ∈ Finset.range k, C :=
              Finset.sum_le_sum fun i hi => hearly i (Finset.mem_range.mp hi) w hw0
        _ = (k : R) * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  · have hlt : N < k := not_le.mp hk
    rw [one_mul, worldProfit_shiftTrader_lt P eval k T w hlt]
    have hsum : worldProfit P eval T w N ≤ ((N + 1 : ℕ) : R) * C := by
      unfold worldProfit
      calc
        ∑ i ∈ Finset.range (N + 1), dayProfit P eval T w i
            ≤ ∑ _i ∈ Finset.range (N + 1), C := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt hlt)
              exact hearly i hik w hw0
        _ = ((N + 1 : ℕ) : R) * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnk : ((N + 1 : ℕ) : R) * C ≤ (k : R) * C :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)) hC0
    linarith

/-- Specification of a budgeted trader `B` for `T` with budget `b` (`lem:budgeter` Parts 1–2):
1. Whenever `T` stays strictly above `-b` through day `n` across all plausible worlds, `B n = T n`.
2. `B` never drops below `-b` on any day `N` and any plausible world `w ∈ W.atDay N`. -/
structure IsBudgeted (W : WorldStream World) (eval : World → Φ → R)
    (P : Market Φ R) (b : R) (T B : Trader Φ R) : Prop where
  /-- Part 1: Unaltered when strictly within budget through day `n`. -/
  eq_of_gt : ∀ n, (∀ m ≤ n, ∀ w ∈ W.atDay m, -b < worldProfit P eval T w m) → B n = T n
  /-- Part 2: Never exceeds budget `b` on any day `N` in any plausible world. -/
  bounded_below : ∀ N, ∀ w ∈ W.atDay N, -b ≤ worldProfit P eval B w N

/-- **Budgeter Part 3 (`lem:budgeter`.3)**: If `T` exploits `P` relative to `W`, and
`B : ℕ → Trader Φ R` provides budgeted versions `B b` at integer budgets `b + 1`, then some
`B b` also exploits `P` relative to `W`. -/
theorem budgeter_preserves_exploits [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R} {T : Trader Φ R}
    (B : ℕ → Trader Φ R)
    (hB : ∀ b : ℕ, IsBudgeted W eval P ((b + 1 : ℕ) : R) T (B b))
    (hT : ExploitsStream W eval P T) :
    ∃ b : ℕ, ExploitsStream W eval P (B b) := by
  rcases hT with ⟨⟨bound, hbound⟩, hhi⟩
  obtain ⟨b, hb⟩ := exists_nat_gt bound
  refine ⟨b, ?_⟩
  have heq : ∀ n, B b n = T n := by
    intro n
    apply (hB b).eq_of_gt n
    intro m _ w hw
    have h1 := hbound m w hw
    have h2 : bound < ((b + 1 : ℕ) : R) := by push_cast; linarith
    linarith
  have hprof_eq : ∀ w N, worldProfit P eval (B b) w N = worldProfit P eval T w N := by
    intro w N
    unfold worldProfit
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [dayProfit, heq n]
  refine ⟨⟨(b + 1 : ℕ), (hB b).bounded_below⟩, fun M => ?_⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi M
  exact ⟨N, w, hw, by rwa [hprof_eq]⟩

/-- **Finite-Cut TradingFirm Construction (`eq:tradingfirm`, L2579)**:
Given a sequence of shifted traders `S k` (`S k n = 0` for `n < k`), budgeted versions `B k b` at
budget `b + 1`, and a day-`n` budget cutoff `C n` above which `B k b n = S k n` for all `k ≤ n`,
combine them into a single finite-sum portfolio on each day `n`:
`∑_{k ≤ n} (∑_{b ≤ C n} 2^{-(k+1)-(b+1)} • B k b n + 2^{-(k+1)-(C n + 1)} • S k n)`. -/
noncomputable def tradingFirmTrader (S : ℕ → Trader Φ R) (B : ℕ → ℕ → Trader Φ R)
    (C : ℕ → ℕ) : Trader Φ R :=
  fun n =>
    ∑ k ∈ Finset.range (n + 1),
      ((∑ b ∈ Finset.range (C n + 1),
          (((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1)) • B k b n) +
        (((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (C n + 1)) • S k n)

/-- On any day `n`, if `B k b n = S k n` for all `k ≤ n` and `b > C n`, then the finite-cut
`tradingFirmTrader` equals the truncated sum up to any `M ≥ C n` plus its corresponding tail. -/
theorem tradingFirm_dayProfit_ge {eval : World → Φ → R}
    {P : Market Φ R} (S : ℕ → Trader Φ R) (B : ℕ → ℕ → Trader Φ R) (C : ℕ → ℕ)
    (hcut : ∀ n, ∀ k ≤ n, ∀ b, C n < b → B k b n = S k n)
    (N : ℕ) (M : ℕ) (hM : ∀ n ≤ N, C n ≤ M) (w : World) (n : ℕ) (hn : n ≤ N) :
    dayProfit P eval (tradingFirmTrader S B C) w n =
      ∑ k ∈ Finset.range (n + 1),
        ((∑ b ∈ Finset.range (M + 1),
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * dayProfit P eval (B k b) w n) +
          ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (M + 1) * dayProfit P eval (S k) w n) := by
  have hdp_sum : ∀ (s : Finset ℕ) (f : ℕ → Portfolio Φ R),
      portfolioProfit P eval (∑ i ∈ s, f i) w n = ∑ i ∈ s, portfolioProfit P eval (f i) w n := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]
  conv_lhs => unfold dayProfit tradingFirmTrader
  rw [hdp_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [portfolioProfit_add, hdp_sum, portfolioProfit_smul]
  have hS_eq : portfolioProfit P eval (S k n) w n = dayProfit P eval (S k) w n := rfl
  rw [hS_eq]
  have hsum_left :
      ∑ b ∈ Finset.range (C n + 1),
        portfolioProfit P eval
          ((((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1)) • B k b n) w n =
      ∑ b ∈ Finset.range (C n + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * dayProfit P eval (B k b) w n := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [portfolioProfit_smul]; rfl
  rw [hsum_left]
  -- Split `Finset.range (M + 1)` at `C n + 1` using `hM n hn`
  have hCM : C n ≤ M := hM n hn
  have htail_identity :
      ∑ b ∈ Finset.Ico (C n + 1) (M + 1), ((1 / 2 : R)) ^ (b + 1) + ((1 / 2 : R)) ^ (M + 1) =
        ((1 / 2 : R)) ^ (C n + 1) := by
    have hsplit : ∑ b ∈ Finset.range (C n + 1), ((1 / 2 : R)) ^ (b + 1) +
        ∑ b ∈ Finset.Ico (C n + 1) (M + 1), ((1 / 2 : R)) ^ (b + 1) =
        ∑ b ∈ Finset.range (M + 1), ((1 / 2 : R)) ^ (b + 1) :=
      Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hCM 1)
    rw [sum_half_pow_succ (C n), sum_half_pow_succ M] at hsplit
    linarith
  have hsplitM :
      ∑ b ∈ Finset.range (M + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * dayProfit P eval (B k b) w n =
      (∑ b ∈ Finset.range (C n + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * dayProfit P eval (B k b) w n) +
      ∑ b ∈ Finset.Ico (C n + 1) (M + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * dayProfit P eval (S k) w n := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hCM 1)]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hgt : C n < b := (Finset.mem_Ico.mp hb).1
    rw [show dayProfit P eval (B k b) w n = dayProfit P eval (S k) w n by
      simp [dayProfit, hcut n k hkn b hgt]]
  rw [hsplitM]
  have hfactor :
      (∑ b ∈ Finset.Ico (C n + 1) (M + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * dayProfit P eval (S k) w n) +
      ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (M + 1) * dayProfit P eval (S k) w n =
      ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (C n + 1) * dayProfit P eval (S k) w n := by
    calc
      _ = ((1 / 2 : R)) ^ (k + 1) * dayProfit P eval (S k) w n *
            (∑ b ∈ Finset.Ico (C n + 1) (M + 1), ((1 / 2 : R)) ^ (b + 1) +
              ((1 / 2 : R)) ^ (M + 1)) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun b _ => by ring
            · ring
      _ = ((1 / 2 : R)) ^ (k + 1) * dayProfit P eval (S k) w n * ((1 / 2 : R)) ^ (C n + 1) := by
            rw [htail_identity]
      _ = _ := by ring
  change _ = _
  linarith

/-- At every finite horizon the firm dominates each budget account up to
a loss of two. The account need not exploit the market. -/
theorem tradingFirm_profit_bound
    {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
    (enum : ℕ → Trader Φ R) (B : ℕ → ℕ → Trader Φ R) (C : ℕ → ℕ)
    (hB : ∀ k b, IsBudgeted W eval P ((b + 1 : ℕ) : R) (shiftTrader k (enum k)) (B k b))
    (hB_zero : ∀ k b n, n < k → B k b n = 0)
    (hcut : ∀ n, ∀ k ≤ n, ∀ b, C n < b → B k b n = shiftTrader k (enum k) n)
    (htail_nonneg : ∀ k N, ∀ w ∈ W.atDay N,
      -((Finset.range (N + 1)).sup C + 2 : R) ≤ worldProfit P eval (shiftTrader k (enum k)) w N)
    (k b N : ℕ) (w : World) (hw : w ∈ W.atDay N) :
    (1/2 : R)^(k+1) * (1/2 : R)^(b+1) * worldProfit P eval (B k b) w N - 2 ≤
      worldProfit P eval (tradingFirmTrader (fun j => shiftTrader j (enum j)) B C) w N := by
  let S : ℕ → Trader Φ R := fun j => shiftTrader j (enum j)
  change _ ≤ worldProfit P eval (tradingFirmTrader S B C) w N
  let M : ℕ := max b ((Finset.range (N + 1)).sup C)
  have hM : ∀ n ≤ N, C n ≤ M := fun n hn =>
    le_trans (Finset.le_sup (f := C) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
      (le_max_right _ _)
  -- Rewrite cumulative profit of `tradingFirmTrader` using common cutoff `M`
  have htotal : worldProfit P eval (tradingFirmTrader S B C) w N =
      ∑ j ∈ Finset.range (N + 1),
        ((∑ b' ∈ Finset.range (M + 1),
            ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N) +
          ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (M + 1) * worldProfit P eval (S j) w N) := by
    unfold worldProfit
    have hstep : ∀ n ∈ Finset.range (N + 1),
        dayProfit P eval (tradingFirmTrader S B C) w n =
          ∑ j ∈ Finset.range (N + 1),
            ((∑ b' ∈ Finset.range (M + 1),
                ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (b' + 1) *
                  dayProfit P eval (B j b') w n) +
              ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (M + 1) *
                dayProfit P eval (S j) w n) := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [tradingFirm_dayProfit_ge S B C hcut N M hM w n hnN]
      symm
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hnN 1)]
      have hzero :
          ∑ j ∈ Finset.Ico (n + 1) (N + 1),
            ((∑ b' ∈ Finset.range (M + 1),
                ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (b' + 1) *
                  dayProfit P eval (B j b') w n) +
              ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (M + 1) *
                dayProfit P eval (S j) w n) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnj : n < j := (Finset.mem_Ico.mp hj).1
        have hSj : S j n = 0 := by simp [S, shiftTrader, not_le.mpr hnj]
        have hBj : ∀ b', B j b' n = 0 := fun b' => hB_zero j b' n hnj
        simp [dayProfit, hSj, hBj]
      rw [hzero, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← Finset.mul_sum]
    · rw [← Finset.mul_sum]
  rw [htotal]
  -- Lower-bound every term except `(k, b)` using budget lower bounds
  have hterm_ge : ∀ j ∈ Finset.range (N + 1),
      (∑ b' ∈ Finset.range (M + 1),
          ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N) +
        ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (M + 1) * worldProfit P eval (S j) w N ≥
      if j = k then
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B k b) w N -
          2 * ((1 / 2 : R)) ^ (j + 1)
      else
        -2 * ((1 / 2 : R)) ^ (j + 1) := by
    intro j _
    have htail_ge :
        -((M + 2 : ℕ) : R) * ((1 / 2 : R)) ^ (M + 1) ≤
          ((1 / 2 : R)) ^ (M + 1) * worldProfit P eval (S j) w N := by
      have h1 := htail_nonneg j N w hw
      have hCM : (((Finset.range (N + 1)).sup C : ℕ) : R) ≤ (M : R) :=
        Nat.cast_le.mpr (le_max_right _ _)
      have h2 : -((M + 2 : ℕ) : R) ≤ worldProfit P eval (S j) w N := by
        push_cast; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : R) ≤ 1 / 2) (M + 1))
      linarith
    have hsum_ge_all : ∀ s : Finset ℕ, s ⊆ Finset.range (M + 1) →
        -(∑ b' ∈ s, ((b' + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b' + 1)) ≤
          ∑ b' ∈ s, ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N := by
      intro s _
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun b' _ => ?_
      have hb' := (hB j b').bounded_below N w hw
      have hmul := mul_le_mul_of_nonneg_left hb'
        (pow_nonneg (by norm_num : (0 : R) ≤ 1 / 2) (b' + 1))
      linarith
    have hgeo_bound :
        (∑ b' ∈ Finset.range (M + 1), ((b' + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b' + 1)) +
          ((M + 2 : ℕ) : R) * ((1 / 2 : R)) ^ (M + 1) ≤ 2 := by
      rw [sum_succ_mul_half_pow_succ M]
      have h1 : ((M + 2 : ℕ) : R) ≤ ((M + 3 : ℕ) : R) := by exact_mod_cast Nat.le_succ (M + 2)
      have h2 := mul_le_mul_of_nonneg_right h1
        (pow_nonneg (by norm_num : (0 : R) ≤ 1 / 2) (M + 1))
      linarith
    have hfactor_j :
        (∑ b' ∈ Finset.range (M + 1),
          ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N) +
        ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (M + 1) * worldProfit P eval (S j) w N =
        ((1 / 2 : R)) ^ (j + 1) *
          ((∑ b' ∈ Finset.range (M + 1),
              ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N) +
            ((1 / 2 : R)) ^ (M + 1) * worldProfit P eval (S j) w N) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun b' _ => by ring
      · ring
    rw [hfactor_j]
    have hj_pos : (0 : R) ≤ ((1 / 2 : R)) ^ (j + 1) := pow_nonneg (by norm_num) _
    split_ifs with hjk
    · subst hjk
      have hb_mem : b ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
      have hsplit_b :
          ∑ b' ∈ Finset.range (M + 1),
              ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N =
          ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B j b) w N +
          ∑ b' ∈ (Finset.range (M + 1)).erase b,
              ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N :=
        (Finset.add_sum_erase _ _ hb_mem).symm
      rw [hsplit_b]
      have herase_le :
          ∑ b' ∈ (Finset.range (M + 1)).erase b,
              ((b' + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b' + 1) ≤
          ∑ b' ∈ Finset.range (M + 1), ((b' + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b' + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
      have herase_ge := hsum_ge_all ((Finset.range (M + 1)).erase b) (Finset.erase_subset _ _)
      have hinner :
          ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B j b) w N - 2 ≤
          ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B j b) w N +
          (∑ b' ∈ (Finset.range (M + 1)).erase b,
              ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N) +
          ((1 / 2 : R)) ^ (M + 1) * worldProfit P eval (S j) w N := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinner hj_pos
      linarith
    · have hall_ge := hsum_ge_all (Finset.range (M + 1)) Finset.Subset.rfl
      have hinner :
          -2 ≤ (∑ b' ∈ Finset.range (M + 1),
              ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N) +
            ((1 / 2 : R)) ^ (M + 1) * worldProfit P eval (S j) w N := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinner hj_pos
      linarith
  have hsum_j :
      ∑ j ∈ Finset.range (N + 1),
        (if j = k then
          ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B k b) w N -
            2 * ((1 / 2 : R)) ^ (j + 1)
        else -2 * ((1 / 2 : R)) ^ (j + 1)) ≤
      ∑ j ∈ Finset.range (N + 1),
        ((∑ b' ∈ Finset.range (M + 1),
            ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (b' + 1) * worldProfit P eval (B j b') w N) +
          ((1 / 2 : R)) ^ (j + 1) * ((1 / 2 : R)) ^ (M + 1) * worldProfit P eval (S j) w N) :=
    Finset.sum_le_sum hterm_ge
  have hloss_lt_two :
      -2 ≤ ∑ j ∈ Finset.range (N + 1), (-2 * ((1 / 2 : R)) ^ (j + 1)) := by
    rw [← Finset.mul_sum, sum_half_pow_succ N]
    have hpow : (0 : R) ≤ ((1 / 2 : R)) ^ (N + 1) := pow_nonneg (by norm_num) _
    linarith
  by_cases hkN : k ≤ N
  · have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)
    have hsplit_k :
        ∑ j ∈ Finset.range (N + 1),
          (if j = k then
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B k b) w N -
              2 * ((1 / 2 : R)) ^ (j + 1)
          else -2 * ((1 / 2 : R)) ^ (j + 1)) =
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B k b) w N +
        ∑ j ∈ Finset.range (N + 1), (-2 * ((1 / 2 : R)) ^ (j + 1)) := by
      have hrew : ∀ j ∈ Finset.range (N + 1),
          (if j = k then
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B k b) w N -
              2 * ((1 / 2 : R)) ^ (j + 1)
          else -2 * ((1 / 2 : R)) ^ (j + 1)) =
          (if j = k then
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B k b) w N
          else 0) + (-2 * ((1 / 2 : R)) ^ (j + 1)) := by
        intro j _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hk_mem]
    linarith
  · -- For `N < k`, `B k b` hasn't started trading yet, so `worldProfit (B k b) w N = 0`!
    have hzero_Bk : worldProfit P eval (B k b) w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnk : n < k := lt_of_lt_of_le (Finset.mem_range.mp hn) (by omega)
      simp [dayProfit, hB_zero k b n hnk]
    have hno_k :
        ∑ j ∈ Finset.range (N + 1),
          (if j = k then
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) * worldProfit P eval (B k b) w N -
              2 * ((1 / 2 : R)) ^ (j + 1)
          else -2 * ((1 / 2 : R)) ^ (j + 1)) =
        ∑ j ∈ Finset.range (N + 1), (-2 * ((1 / 2 : R)) ^ (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ k := by
        have := Finset.mem_range.mp hj
        omega
      simp [hne]
    rw [hzero_Bk, mul_zero]
    linarith

/-- **TradingFirm Dominance (`lem:tfdom`, `arXiv:1609.03543`)**:
If `S k := shiftTrader k (enum k)` has budgeted versions `B k b` (at budget `b + 1`) that agree
with `S k` above cutoff `C n`, and *any* trader `enum k` exploits `P` relative to `W` (with early
prefix bounded on `W.atDay 0`), then `tradingFirmTrader S B C` also exploits `P` relative to `W`. -/
theorem tradingFirm_dominance [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
    (enum : ℕ → Trader Φ R) (B : ℕ → ℕ → Trader Φ R) (C : ℕ → ℕ)
    (hB : ∀ k b, IsBudgeted W eval P ((b + 1 : ℕ) : R) (shiftTrader k (enum k)) (B k b))
    (hB_zero : ∀ k b n, n < k → B k b n = 0)
    (hcut : ∀ n, ∀ k ≤ n, ∀ b, C n < b → B k b n = shiftTrader k (enum k) n)
    (htail_nonneg : ∀ k N, ∀ w ∈ W.atDay N,
      -((Finset.range (N + 1)).sup C + 2 : R) ≤ worldProfit P eval (shiftTrader k (enum k)) w N)
    {k : ℕ} {C₀ : R} (hC₀ : 0 ≤ C₀)
    (hearly : ∀ i < k, ∀ w ∈ W.atDay 0, dayProfit P eval (enum k) w i ≤ C₀)
    (hexp : ExploitsStream W eval P (enum k)) :
    ExploitsStream W eval P (tradingFirmTrader (fun j => shiftTrader j (enum j)) B C) := by
  let S : ℕ → Trader Φ R := fun j => shiftTrader j (enum j)
  have hS_exp : ExploitsStream W eval P (S k) :=
    shiftTrader_exploits k hC₀ hearly hexp
  obtain ⟨b, hBk_exp⟩ := budgeter_preserves_exploits (B k) (hB k) hS_exp
  refine exploitsStream_of_linear_dom
    (c₁ := ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1)) (c₂ := 2)
    (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) ?_ hBk_exp
  exact tradingFirm_profit_bound enum B C hB hB_zero hcut htail_nonneg k b

/-- **Main Theorem (`thm:lia`, `arXiv:1609.03543`)**:
If market `P` satisfies the `MarketMaker` bound against `tradingFirmTrader` over a countable
enumeration covering `𝒯`, then `P` is a **Logical Inductor**
(`IsLogicalInductorStream W eval 𝒯 P`). -/
theorem lia_is_logical_inductor [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R} {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (enum : ℕ → Trader Φ R) (B : ℕ → ℕ → Trader Φ R) (C : ℕ → ℕ)
    (hcover : ∀ T ∈ 𝒯, ∃ k, enum k = T)
    (hearly_bound : ∀ k, ∃ C₀ : R, 0 ≤ C₀ ∧ ∀ i < k, ∀ w ∈ W.atDay 0,
      dayProfit P eval (enum k) w i ≤ C₀)
    (hB : ∀ k b, IsBudgeted W eval P ((b + 1 : ℕ) : R) (shiftTrader k (enum k)) (B k b))
    (hB_zero : ∀ k b n, n < k → B k b n = 0)
    (hcut : ∀ n, ∀ k ≤ n, ∀ b, C n < b → B k b n = shiftTrader k (enum k) n)
    (htail_nonneg : ∀ k N, ∀ w ∈ W.atDay N,
      -((Finset.range (N + 1)).sup C + 2 : R) ≤ worldProfit P eval (shiftTrader k (enum k)) w N)
    (hMM : ∀ n, ∀ w ∈ W.atDay n,
      dayProfit P eval (tradingFirmTrader (fun j => shiftTrader j (enum j)) B C) w n ≤
        ((1 / 2 : R)) ^ (n + 1)) :
    IsLogicalInductorStream W eval 𝒯 P := by
  intro T hT hexp
  obtain ⟨k, rfl⟩ := hcover T hT
  obtain ⟨C₀, hC₀, hearly⟩ := hearly_bound k
  have htf := tradingFirm_dominance enum B C hB hB_zero hcut htail_nonneg hC₀ hearly hexp
  exact marketMaker_not_exploits hMM htf

end TradingFirm

end Rati.LogicalInduction.Construction
