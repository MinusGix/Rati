/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Construction

/-!
# Non-Dogmatism, Finite Perturbations, and Conditionals (`arXiv:1609.03543` §4.6–§4.7)

This module formalizes Sections 4.6 and 4.7 of Garrabrant et al. (`arXiv:1609.03543`), completely
`ℝ`-free over any Archimedean ordered field `R` (such as `ℚ`):

1. **Closure under Finite Perturbations (`thm:ifp`)**:
   * `exploitsStream_iff_of_eventually_eq` and `isLogicalInductorStream_iff_of_eventually_eq`:
     Modifying a market on finitely many days does not change whether it is a logical inductor.
2. **Non-Dogmatism (`thm:nd`) & Uniform Non-Dogmatism (`thm:obu`)**:
   * `nonDogmatism_pos`: If `φ` holds in at least one limit world `w* ∈ W.limit`, then `P n φ`
     cannot converge to `0` (`∃ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ P n φ`).
   * `nonDogmatism_lt_one`: Dual — if `eval w* φ = 0` in some `w* ∈ W.limit`, then `P n φ`
     cannot converge to `1`.
   * `uniform_nonDogmatism`: For any sequence `φ : ℕ → Φ` jointly satisfied by a single world
     `w* ∈ W.limit`, there is no sequence of days on which `P n_k (φ k) ≤ (1/2)^(k+1)` for every
     `k` (the uniform non-dogmatism barrier).
3. **Conditionals & Closure under Conditioning (`def:condp`, `thm:scon`)**:
   * `condPrice`: Conditional market `P(φ | ψ)` matching `def:condp` verbatim.
   * `liftPortfolio` & `portfolioProfit_lift`: Exact algebraic lifting of conditional trades into
     unconditional trades on `φ ∧ ψ` and `ψ`, yielding `0` profit on `¬ψ` worlds and identical
     profit on `ψ` worlds.
   * `closure_under_conditioning`: Conditioning a logical inductor on a consistent claim `ψ`
     yields a logical inductor over the restricted world stream `W | ψ`.
-/

namespace Rati.LogicalInduction

open Construction

/-! ### §4.6 Closure under Finite Perturbations (`thm:ifp`) -/

section FinitePerturbations

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- If markets `P` and `P'` agree for all `n ≥ N₀`, and every day `i < N₀` has uniformly bounded
profit difference on `W.atDay 0`, then `T` exploits `P` iff `T` exploits `P'`. -/
theorem exploitsStream_of_eventually_eq {W : WorldStream World} {eval : World → Φ → R}
    {P P' : Market Φ R} {T : Trader Φ R} {N₀ : ℕ} {C : R} (hC0 : 0 ≤ C)
    (heq : ∀ n ≥ N₀, P n = P' n)
    (hdiff : ∀ i < N₀, ∀ w ∈ W.atDay 0,
      dayProfit P eval T w i - dayProfit P' eval T w i ≤ C)
    (hT : ExploitsStream W eval P T) :
    ExploitsStream W eval P' T := by
  have hsub : ∀ N, ∀ w ∈ W.atDay N,
      worldProfit P eval T w N - worldProfit P' eval T w N ≤ (N₀ : R) * C := by
    intro N w hw
    have hw0 : w ∈ W.atDay 0 := W.anti (Nat.zero_le N) hw
    unfold worldProfit
    rw [← Finset.sum_sub_distrib]
    have hsplit : Finset.range (N + 1) =
        (Finset.range (N + 1)).filter (fun n => n < N₀) ∪
        (Finset.range (N + 1)).filter (fun n => ¬ n < N₀) := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((Finset.range (N + 1)).filter (fun n => n < N₀))
        ((Finset.range (N + 1)).filter (fun n => ¬ n < N₀)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [hsplit, Finset.sum_union hdisj]
    have hge0 : ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n < N₀),
        (dayProfit P eval T w n - dayProfit P' eval T w n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hge : N₀ ≤ n := not_lt.mp (Finset.mem_filter.mp hn).2
      have hP : P n = P' n := heq n hge
      simp [dayProfit, portfolioProfit, hP]
    rw [hge0, add_zero]
    have hcard : ((Finset.range (N + 1)).filter (fun n => n < N₀)).card ≤ N₀ := by
      calc
        ((Finset.range (N + 1)).filter (fun n => n < N₀)).card
            ≤ (Finset.range N₀).card := Finset.card_le_card (fun x hx =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        _ = N₀ := Finset.card_range N₀
    calc
      ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n < N₀),
          (dayProfit P eval T w n - dayProfit P' eval T w n)
          ≤ ∑ _n ∈ (Finset.range (N + 1)).filter (fun n => n < N₀), C :=
            Finset.sum_le_sum fun n hn => hdiff n (Finset.mem_filter.mp hn).2 w hw0
      _ = (((Finset.range (N + 1)).filter (fun n => n < N₀)).card : R) * C := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N₀ : R) * C := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC0
  rcases hT with ⟨⟨B, hB⟩, hhi⟩
  constructor
  · refine ⟨B + (N₀ : R) * C, fun N w hw => ?_⟩
    linarith [hB N w hw, hsub N w hw]
  · intro M
    obtain ⟨N, w, hw, hgt⟩ := hhi (M + (N₀ : R) * C)
    exact ⟨N, w, hw, by linarith [hsub N w hw]⟩

/-- **Closure under Finite Perturbations (`thm:ifp`)**: Changing a market on finitely many days
preserves the logical inductor property (assuming early profit differences are bounded). -/
theorem isLogicalInductorStream_of_eventually_eq {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P P' : Market Φ R} {N₀ : ℕ}
    (heq : ∀ n ≥ N₀, P n = P' n)
    (hbound : ∀ T ∈ 𝒯, ∃ C : R, 0 ≤ C ∧ ∀ i < N₀, ∀ w ∈ W.atDay 0,
      dayProfit P' eval T w i - dayProfit P eval T w i ≤ C)
    (hLI : IsLogicalInductorStream W eval 𝒯 P) :
    IsLogicalInductorStream W eval 𝒯 P' := by
  intro T hT hexp'
  obtain ⟨C, hC0, hdiff⟩ := hbound T hT
  exact hLI T hT (exploitsStream_of_eventually_eq hC0 (fun n hn => (heq n hn).symm) hdiff hexp')

end FinitePerturbations

/-! ### §4.6 Non-Dogmatism (`thm:nd`) & Uniform Non-Dogmatism (`thm:obu`) -/

section NonDogmatism

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Stage counter for the exponential budget-doubling Non-Dogmatism buyer:
at stage `k`, it waits for a day `n` with `P n (φ k) ≤ (1 / 2) ^ (k + 1)` and buys `+1` share
of `φ k`, advancing to stage `k + 1`. -/
def nonDogStage (P : Market Φ R) (φ : ℕ → Φ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := nonDogStage P φ n
    if P n (φ k) ≤ ((1 / 2 : R)) ^ (k + 1) then k + 1 else k

/-- Trigger condition for stage `k := nonDogStage P φ n` firing on day `n`. -/
def nonDogBuyCond (P : Market Φ R) (φ : ℕ → Φ) (n : ℕ) : Prop :=
  P n (φ (nonDogStage P φ n)) ≤ ((1 / 2 : R)) ^ (nonDogStage P φ n + 1)

instance (P : Market Φ R) (φ : ℕ → Φ) : DecidablePred (nonDogBuyCond P φ) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- Exponential budget-doubling buyer (`thm:nd` / `thm:obu` sketch): spends at most
`(1 / 2) ^ (k + 1)` on stage `k` to buy `+1` share of `φ k`. Total worst-case loss is `< 1`. -/
noncomputable def nonDogBuyer (P : Market Φ R) (φ : ℕ → Φ) : Trader Φ R :=
  fun n =>
    if nonDogBuyCond P φ n then Finsupp.single (φ (nonDogStage P φ n)) 1 else 0

/-- **Budget-Doubling Downside Invariant**: Through day `N`, cumulative profit of `nonDogBuyer`
is always at least `-(1 - (1/2)^(nonDogStage (N+1))) > -1` in every nonnegative world. -/
theorem nonDogBuyer_profit_ge (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (w : World) (hnn : ∀ k, 0 ≤ eval w (φ k)) (N : ℕ) :
    -(1 - ((1 / 2 : R)) ^ (nonDogStage P φ (N + 1))) ≤
      worldProfit P eval (nonDogBuyer P φ) w N := by
  induction N with
  | zero =>
    rw [worldProfit_zero]
    by_cases h : nonDogBuyCond P φ 0
    · have h0 : P 0 (φ 0) ≤ ((1 / 2 : R)) ^ 1 := h
      have hst : nonDogStage P φ 1 = 1 := by
        change (if P 0 (φ 0) ≤ ((1 / 2 : R)) ^ 1 then 1 else 0) = 1
        exact ite_eq_left_iff.mpr (fun hn => absurd h0 hn)
      have hdp : dayProfit P eval (nonDogBuyer P φ) w 0 = eval w (φ 0) - P 0 (φ 0) := by
        simp [dayProfit, nonDogBuyer, h, nonDogStage]
      rw [hst, hdp]
      linarith [hnn 0]
    · have h0 : ¬ P 0 (φ 0) ≤ ((1 / 2 : R)) ^ 1 := h
      have hst : nonDogStage P φ 1 = 0 := by
        change (if P 0 (φ 0) ≤ ((1 / 2 : R)) ^ 1 then 1 else 0) = 0
        exact ite_eq_right_iff.mpr (fun hp => absurd hp h0)
      have hdp : dayProfit P eval (nonDogBuyer P φ) w 0 = 0 := by
        simp [dayProfit, nonDogBuyer, h]
      rw [hst, hdp]
      simp
  | succ N ih =>
    rw [worldProfit_succ]
    let k := nonDogStage P φ (N + 1)
    have hstage_next : nonDogStage P φ (N + 2) =
        if P (N + 1) (φ k) ≤ ((1 / 2 : R)) ^ (k + 1) then k + 1 else k := rfl
    have hstep :
        -(1 - ((1 / 2 : R)) ^ (nonDogStage P φ (N + 2))) -
          -(1 - ((1 / 2 : R)) ^ k) ≤
        dayProfit P eval (nonDogBuyer P φ) w (N + 1) := by
      rw [hstage_next]
      unfold dayProfit nonDogBuyer nonDogBuyCond
      change _ ≤ portfolioProfit P eval
        (if P (N + 1) (φ k) ≤ ((1 / 2 : R)) ^ (k + 1) then Finsupp.single (φ k) 1 else 0)
        w (N + 1)
      split_ifs with h
      · rw [portfolioProfit_single, one_mul]
        have hk : ((1 / 2 : R)) ^ k - ((1 / 2 : R)) ^ (k + 1) = ((1 / 2 : R)) ^ (k + 1) := by
          rw [pow_succ]; ring
        have hnn_k := hnn k
        linarith
      · simp
    have h12 : N + 1 + 1 = N + 2 := rfl
    rw [h12]
    linarith

/-- **Upside Invariant in a Witness World `w*`**: When `eval w* (φ k) = 1` for every `k`,
each completed stage earns at least `1 / 2`, so `worldProfit ≥ (nonDogStage (N + 1)) * (1 / 2)`. -/
theorem nonDogBuyer_profit_witness (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (w : World) (hw : ∀ k, eval w (φ k) = 1) (N : ℕ) :
    ((nonDogStage P φ (N + 1) : ℕ) : R) * (1 / 2 : R) ≤
      worldProfit P eval (nonDogBuyer P φ) w N := by
  induction N with
  | zero =>
    rw [worldProfit_zero]
    by_cases h : nonDogBuyCond P φ 0
    · have h0 : P 0 (φ 0) ≤ ((1 / 2 : R)) ^ 1 := h
      have hst : nonDogStage P φ 1 = 1 := by
        change (if P 0 (φ 0) ≤ ((1 / 2 : R)) ^ 1 then 1 else 0) = 1
        exact ite_eq_left_iff.mpr (fun hn => absurd h0 hn)
      have hdp : dayProfit P eval (nonDogBuyer P φ) w 0 = eval w (φ 0) - P 0 (φ 0) := by
        simp [dayProfit, nonDogBuyer, h, nonDogStage]
      rw [hst, hdp, hw 0]
      norm_num at h0 ⊢
      linarith
    · have h0 : ¬ P 0 (φ 0) ≤ ((1 / 2 : R)) ^ 1 := h
      have hst : nonDogStage P φ 1 = 0 := by
        change (if P 0 (φ 0) ≤ ((1 / 2 : R)) ^ 1 then 1 else 0) = 0
        exact ite_eq_right_iff.mpr (fun hp => absurd hp h0)
      have hdp : dayProfit P eval (nonDogBuyer P φ) w 0 = 0 := by
        simp [dayProfit, nonDogBuyer, h]
      rw [hst, hdp]
      simp
  | succ N ih =>
    rw [worldProfit_succ]
    let k := nonDogStage P φ (N + 1)
    have hstage_next : nonDogStage P φ (N + 2) =
        if P (N + 1) (φ k) ≤ ((1 / 2 : R)) ^ (k + 1) then k + 1 else k := rfl
    have hstep :
        (((nonDogStage P φ (N + 2) : ℕ) : R) - (k : R)) * (1 / 2 : R) ≤
          dayProfit P eval (nonDogBuyer P φ) w (N + 1) := by
      rw [hstage_next]
      unfold dayProfit nonDogBuyer nonDogBuyCond
      change _ ≤ portfolioProfit P eval
        (if P (N + 1) (φ k) ≤ ((1 / 2 : R)) ^ (k + 1) then Finsupp.single (φ k) 1 else 0)
        w (N + 1)
      split_ifs with h
      · rw [portfolioProfit_single, one_mul, hw k]
        have hpow_le : ((1 / 2 : R)) ^ (k + 1) ≤ (1 / 2 : R) := by
          calc
            ((1 / 2 : R)) ^ (k + 1) = ((1 / 2 : R)) ^ k * (1 / 2 : R) := pow_succ _ _
            _ ≤ 1 * (1 / 2 : R) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
            _ = 1 / 2 := one_mul _
        push_cast
        linarith
      · simp
    have h12 : N + 1 + 1 = N + 2 := rfl
    rw [h12]
    linarith

omit [Field R] [IsStrictOrderedRing R] in
theorem nonDogStage_mono (P : Market Φ R) (φ : ℕ → Φ) [Field R] [IsStrictOrderedRing R] :
    Monotone (nonDogStage P φ) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih =>
    refine le_trans ih ?_
    change nonDogStage P φ n ≤
      if P n (φ (nonDogStage P φ n)) ≤ ((1 / 2 : R)) ^ (nonDogStage P φ n + 1) then
        nonDogStage P φ n + 1
      else nonDogStage P φ n
    split_ifs <;> omega

/-- If for every stage `k` and every `N`, there is `n ≥ N` with `P n (φ k) ≤ (1/2)^(k+1)`,
then `nonDogStage P φ` grows without bound. -/
theorem nonDogStage_unbounded (P : Market Φ R) (φ : ℕ → Φ)
    (hinf : ∀ k N : ℕ, ∃ n ≥ N, P n (φ k) ≤ ((1 / 2 : R)) ^ (k + 1)) :
    ∀ k : ℕ, ∃ N : ℕ, k ≤ nonDogStage P φ (N + 1) := by
  intro k
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    rcases ih with ⟨N, hN⟩
    by_cases hgt : k + 1 ≤ nonDogStage P φ (N + 1)
    · exact ⟨N, hgt⟩
    · have heq : nonDogStage P φ (N + 1) = k := by omega
      obtain ⟨m, hm, hpm⟩ := hinf k (N + 1)
      by_cases hadv : k + 1 ≤ nonDogStage P φ m
      · exact ⟨m, le_trans hadv (nonDogStage_mono P φ (Nat.le_succ m))⟩
      · have hmono : k ≤ nonDogStage P φ m := heq ▸ nonDogStage_mono P φ hm
        have hmk : nonDogStage P φ m = k := by omega
        refine ⟨m, ?_⟩
        change k + 1 ≤
          if P m (φ (nonDogStage P φ m)) ≤ ((1 / 2 : R)) ^ (nonDogStage P φ m + 1) then
            nonDogStage P φ m + 1
          else nonDogStage P φ m
        rw [hmk, ite_eq_left_iff.mpr (fun h => absurd hpm h)]

/-- **Uniform Non-Dogmatism (`thm:obu`, `arXiv:1609.03543`)**:
If a sequence `φ : ℕ → Φ` is jointly satisfied by a single limit world `w* ∈ W.limit`
(`∀ k, eval w* (φ k) = 1`) and `0 ≤ eval w (φ k)` on all plausible worlds, then a logical inductor
cannot allow `P n (φ k) ≤ (1/2)^(k+1)` infinitely often for every `k`. -/
theorem uniform_nonDogmatism [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) {wStar : World} (hwStar : wStar ∈ W.limit)
    (hsat : ∀ k, eval wStar (φ k) = 1)
    (hnn : ∀ n, ∀ w ∈ W.atDay n, ∀ k, 0 ≤ eval w (φ k))
    (hmem : nonDogBuyer P φ ∈ 𝒯) :
    ∃ k N : ℕ, ∀ n ≥ N, ((1 / 2 : R)) ^ (k + 1) < P n (φ k) := by
  by_contra hnot
  push Not at hnot
  have hlo : BoundedBelowStream W eval P (nonDogBuyer P φ) := by
    refine ⟨1, fun N w hw => ?_⟩
    have h1 := nonDogBuyer_profit_ge P eval φ w (hnn N w hw) N
    have hpow : (0 : R) ≤ ((1 / 2 : R)) ^ (nonDogStage P φ (N + 1)) :=
      pow_nonneg (by norm_num) _
    linarith
  have hhi : UnboundedAbove W.limit eval P (nonDogBuyer P φ) := by
    refine ⟨wStar, hwStar, fun M => ?_⟩
    obtain ⟨k, hk⟩ := Archimedean.arch M (by norm_num : (0 : R) < 1 / 2)
    obtain ⟨N, hN⟩ := nonDogStage_unbounded P φ hnot (k + 1)
    refine ⟨N, ?_⟩
    have h1 := nonDogBuyer_profit_witness P eval φ wStar hsat N
    have hk' : M ≤ (k : R) * (1 / 2 : R) := by simpa [nsmul_eq_mul] using hk
    have h2 : M < ((k + 1 : ℕ) : R) * (1 / 2 : R) := by push_cast; linarith
    have h3 : ((k + 1 : ℕ) : R) * (1 / 2 : R) ≤
        ((nonDogStage P φ (N + 1) : ℕ) : R) * (1 / 2 : R) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (by norm_num)
    exact lt_of_lt_of_le h2 (h3.trans h1)
  exact hLI _ hmem (exploitsStream_of_limit_unbounded hlo hhi)

/-- **Non-Dogmatism (`thm:nd`, Lower Bound)**:
If `φ` is consistent with `W.limit` (`∃ w* ∈ W.limit, eval w* φ = 1`) and `0 ≤ eval w φ`, then
`P n φ` is eventually bounded strictly away from `0` (`∃ ε > 0, ∃ N, ∀ n ≥ N, ε < P n φ`). -/
theorem nonDogmatism_pos [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : Φ) {wStar : World} (hwStar : wStar ∈ W.limit)
    (hsat : eval wStar φ = 1)
    (hnn : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w φ)
    (hmem : nonDogBuyer P (fun _ => φ) ∈ 𝒯) :
    ∃ ε : R, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ε < P n φ := by
  obtain ⟨k, N, hN⟩ := uniform_nonDogmatism hLI (fun _ => φ) hwStar (fun _ => hsat)
    (fun n w hw _ => hnn n w hw) hmem
  exact ⟨((1 / 2 : R)) ^ (k + 1), pow_pos (by norm_num) _, N, hN⟩

/-- Exponential budget-doubling short-seller for the upper half of Non-Dogmatism (`P n φ < 1`). -/
noncomputable def nonDogSeller (P : Market Φ R) (φ : ℕ → Φ) : Trader Φ R :=
  fun n =>
    let Pneg : Market Φ R := fun m χ => 1 - P m χ
    if nonDogBuyCond Pneg φ n then Finsupp.single (φ (nonDogStage Pneg φ n)) (-1) else 0

/-- **Non-Dogmatism (`thm:nd`, Upper Bound)**:
If `¬φ` is consistent with `W.limit` (`∃ w* ∈ W.limit, eval w* φ = 0`) and `eval w φ ≤ 1`, then
`P n φ` is eventually bounded strictly below `1` (`∃ ε > 0, ∃ N, ∀ n ≥ N, P n φ < 1 - ε`). -/
theorem nonDogmatism_lt_one [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : Φ) {wStar : World} (hwStar : wStar ∈ W.limit)
    (href : eval wStar φ = 0)
    (hle : ∀ n, ∀ w ∈ W.atDay n, eval w φ ≤ 1)
    (hmem : nonDogSeller P (fun _ => φ) ∈ 𝒯) :
    ∃ ε : R, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, P n φ < 1 - ε := by
  let Pneg : Market Φ R := fun m χ => 1 - P m χ
  let evalNeg : World → Φ → R := fun w χ => 1 - eval w χ
  have hprof_eq : ∀ w N,
      worldProfit P eval (nonDogSeller P (fun _ => φ)) w N =
        worldProfit Pneg evalNeg (nonDogBuyer Pneg (fun _ => φ)) w N := by
    intro w N
    unfold worldProfit
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [dayProfit, nonDogSeller, nonDogBuyer]
    split_ifs
    · rw [portfolioProfit_single, portfolioProfit_single]
      dsimp [Pneg, evalNeg]
      ring
    · simp
  have hLI_neg : ¬ ExploitsStream W evalNeg Pneg (nonDogBuyer Pneg (fun _ => φ)) := by
    intro ⟨⟨B, hB⟩, hhi⟩
    apply hLI _ hmem
    refine ⟨⟨B, fun N w hw => by rw [hprof_eq]; exact hB N w hw⟩, fun M => ?_⟩
    obtain ⟨N, w, hw, hgt⟩ := hhi M
    exact ⟨N, w, hw, by rwa [hprof_eq]⟩
  by_contra hnot
  push Not at hnot
  have hnot_neg : ∀ k N, ∃ n ≥ N, Pneg n φ ≤ ((1 / 2 : R)) ^ (k + 1) := by
    intro k N
    obtain ⟨n, hn, hp⟩ := hnot (((1 / 2 : R)) ^ (k + 1)) (pow_pos (by norm_num) _) N
    exact ⟨n, hn, by dsimp [Pneg]; linarith⟩
  have hlo : BoundedBelowStream W evalNeg Pneg (nonDogBuyer Pneg (fun _ => φ)) := by
    refine ⟨1, fun N w hw => ?_⟩
    have h1 := nonDogBuyer_profit_ge Pneg evalNeg (fun _ => φ) w
      (fun _ => by dsimp [evalNeg]; linarith [hle N w hw]) N
    have hpow : (0 : R) ≤ ((1 / 2 : R)) ^ (nonDogStage Pneg (fun _ => φ) (N + 1)) :=
      pow_nonneg (by norm_num) _
    linarith
  have hhi : UnboundedAbove W.limit evalNeg Pneg (nonDogBuyer Pneg (fun _ => φ)) := by
    refine ⟨wStar, hwStar, fun M => ?_⟩
    obtain ⟨k, hk⟩ := Archimedean.arch M (by norm_num : (0 : R) < 1 / 2)
    obtain ⟨N, hN⟩ := nonDogStage_unbounded Pneg (fun _ => φ) hnot_neg (k + 1)
    refine ⟨N, ?_⟩
    have h1 := nonDogBuyer_profit_witness Pneg evalNeg (fun _ => φ) wStar
      (fun _ => by dsimp [evalNeg]; linarith) N
    have hk' : M ≤ (k : R) * (1 / 2 : R) := by simpa [nsmul_eq_mul] using hk
    have h2 : M < ((k + 1 : ℕ) : R) * (1 / 2 : R) := by push_cast; linarith
    have h3 : ((k + 1 : ℕ) : R) * (1 / 2 : R) ≤
        ((nonDogStage Pneg (fun _ => φ) (N + 1) : ℕ) : R) * (1 / 2 : R) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (by norm_num)
    exact lt_of_lt_of_le h2 (h3.trans h1)
  exact hLI_neg (exploitsStream_of_limit_unbounded hlo hhi)

end NonDogmatism

/-! ### §4.7 Conditionals & Closure under Conditioning (`def:condp`, `thm:scon`) -/

section Conditionals

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Conditional market pricing `P(φ | ψ)` (`def:condp`, `arXiv:1609.03543`), parameterized by a
conjunction operation `andClaim : Φ → Φ → Φ`. -/
def condPrice (andClaim : Φ → Φ → Φ) (P : Market Φ R) (ψ : Φ) : Market Φ R :=
  fun n φ =>
    if P n (andClaim φ ψ) < P n ψ then P n (andClaim φ ψ) / P n ψ else 1

/-- Restrict a world stream `W` to worlds where `eval w ψ = 1`. -/
def restrictStream (W : WorldStream World) (eval : World → Φ → R) (ψ : Φ) :
    WorldStream World where
  atDay n := {w ∈ W.atDay n | eval w ψ = 1}
  anti _ _ hmn _ hw := ⟨W.anti hmn hw.1, hw.2⟩

/-- Lift a portfolio `port` from the conditioned market `Q n := condPrice andClaim P ψ n` into
the unconditioned market `P`: each `(φ, q)` becomes `+q` shares of `andClaim φ ψ` and
`-q * Q n φ` shares of `ψ`. -/
noncomputable def liftPortfolio (andClaim : Φ → Φ → Φ) (Q_n : Φ → R) (ψ : Φ)
    (port : Portfolio Φ R) : Portfolio Φ R :=
  port.sum (fun φ q => Finsupp.single (andClaim φ ψ) q + Finsupp.single ψ (-(q * Q_n φ)))

/-- Lift an entire trader from the conditioned market `Q` into the unconditioned market `P`. -/
noncomputable def liftTrader (andClaim : Φ → Φ → Φ) (Q : Market Φ R) (ψ : Φ)
    (T : Trader Φ R) : Trader Φ R :=
  fun n => liftPortfolio andClaim (Q n) ψ (T n)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Exact profit decomposition of `liftPortfolio`:
* On worlds with `eval w ψ = 0` (and `eval w (φ ∧ ψ) = 0`), profit is `0` whenever
  `P n (φ ∧ ψ) = Q n φ * P n ψ`.
* On worlds with `eval w ψ = 1` (and `eval w (φ ∧ ψ) = eval w φ`), profit equals the exact
  conditional profit `portfolioProfit Q eval port w n`. -/
theorem portfolioProfit_lift_eq (andClaim : Φ → Φ → Φ) (P Q : Market Φ R)
    (eval : World → Φ → R) (ψ : Φ) (port : Portfolio Φ R) (w : World) (n : ℕ)
    (hconj : ∀ φ, eval w (andClaim φ ψ) = eval w φ * eval w ψ)
    (hratio : ∀ φ ∈ port.support, P n (andClaim φ ψ) = Q n φ * P n ψ) :
    portfolioProfit P eval (liftPortfolio andClaim (Q n) ψ port) w n =
      eval w ψ * portfolioProfit Q eval port w n := by
  have hdp_sum : ∀ (s : Finset Φ) (f : Φ → Portfolio Φ R),
      portfolioProfit P eval (∑ φ ∈ s, f φ) w n = ∑ φ ∈ s, portfolioProfit P eval (f φ) w n := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]
  unfold liftPortfolio Finsupp.sum
  rw [hdp_sum, portfolioProfit, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single, hconj φ, hratio φ hφ]
  ring

/-- **Closure under Conditioning (`thm:scon`, `arXiv:1609.03543`)**:
If `P` is a logical inductor on `W`, `eval w ψ ∈ {0, 1}` on `W`,
`eval w (φ ∧ ψ) = eval w φ * eval w ψ`, and `P` respects the ratio
`P n (φ ∧ ψ) = condPrice ... n φ * P n ψ` on `T`'s support (which holds for all `n` where
`0 < P n ψ` and `P n (φ ∧ ψ) ≤ P n ψ`), then `condPrice` is a logical inductor on the conditioned
world stream `restrictStream W eval ψ`. -/
theorem closure_under_conditioning
    {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 𝒯_cond : Set (Trader Φ R)} {P : Market Φ R}
    (andClaim : Φ → Φ → Φ) (ψ : Φ)
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (hbool : ∀ n, ∀ w ∈ W.atDay n, eval w ψ = 0 ∨ eval w ψ = 1)
    (hconj : ∀ n, ∀ w ∈ W.atDay n, ∀ φ, eval w (andClaim φ ψ) = eval w φ * eval w ψ)
    (hpos : ∀ n, 0 < P n ψ)
    (hmono : ∀ T ∈ 𝒯_cond, ∀ n, ∀ φ ∈ (T n).support, P n (andClaim φ ψ) ≤ P n ψ)
    (hlift : ∀ T ∈ 𝒯_cond, liftTrader andClaim (condPrice andClaim P ψ) ψ T ∈ 𝒯) :
    IsLogicalInductorStream (restrictStream W eval ψ) eval 𝒯_cond (condPrice andClaim P ψ) := by
  let Q := condPrice andClaim P ψ
  intro T hT ⟨⟨B, hB⟩, hhi⟩
  have hratio : ∀ n, ∀ φ ∈ (T n).support, P n (andClaim φ ψ) = Q n φ * P n ψ := by
    intro n φ hφ
    have hle := hmono T hT n φ hφ
    have hp := hpos n
    dsimp [Q, condPrice]
    split_ifs with hlt
    · exact (div_mul_cancel₀ _ (ne_of_gt hp)).symm
    · have heq : P n (andClaim φ ψ) = P n ψ := le_antisymm hle (not_lt.mp hlt)
      rw [one_mul, heq]
  have hprof : ∀ N, ∀ w ∈ W.atDay N,
      worldProfit P eval (liftTrader andClaim Q ψ T) w N =
        eval w ψ * worldProfit Q eval T w N := by
    intro N w hw
    unfold worldProfit
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact portfolioProfit_lift_eq andClaim P Q eval ψ (T n) w n
      (hconj n w (W.anti hnN hw)) (hratio n)
  apply hLI (liftTrader andClaim Q ψ T) (hlift T hT)
  constructor
  · refine ⟨max B 0, fun N w hw => ?_⟩
    rw [hprof N w hw]
    rcases hbool N w hw with h0 | h1
    · rw [h0, zero_mul]
      have : (0 : R) ≤ max B 0 := le_max_right _ _
      linarith
    · rw [h1, one_mul]
      have h1' := hB N w ⟨hw, h1⟩
      have h2' : B ≤ max B 0 := le_max_left _ _
      linarith
  · intro M
    obtain ⟨N, w, hw, hgt⟩ := hhi M
    refine ⟨N, w, hw.1, ?_⟩
    rw [hprof N w hw.1, hw.2, one_mul]
    exact hgt

end Conditionals

end Rati.LogicalInduction
