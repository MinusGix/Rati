/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Introspection
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Remaining Paper Properties: Persistence, Kelly Feedback Unbiasedness, Occam Bounds,
Expectations of Probabilities, and Weighted Self-Trust (`arXiv:1609.03543` §4.2–§4.12)

This module caps off the remaining Section 4 theorems of Garrabrant et al. (`arXiv:1609.03543`),
100% `ℝ`-free over any Archimedean ordered field `R` (such as `ℚ`):

1. **§4.2 Persistence of Knowledge (`thm:perkno`)**:
   * `persistence_of_knowledge_upper`, `persistence_of_knowledge_lower`,
     `persistence_of_knowledge`: If `P_m (φ k) → p k` as `m → ∞`, then
     `sup_{m ≥ n} |P_m (φ n) - p n| → 0`.
2. **§4.3–§4.4 Kelly-Betting Wealth Growth, Unbiasedness From Feedback (`thm:wub`), and
   Learning Pseudorandom Frequencies**:
   * `prod_one_add_unbounded_of_sum_unbounded`: Purely algebraic (`ℚ`-native, zero-`log`,
     zero-`exp`) proof that if `x_j ≥ -1/2` and `∑ (x_j - 2 x_j^2)` is unbounded above, then
     the multiplicative Kelly wealth `∏ (1 + x_j)` is unbounded above.
   * `kelly_unbiasedness_from_feedback_lower` & `kelly_unbiasedness_from_feedback_upper`:
     Full convergence `|weightedBias k| < δ` eventually under good feedback.
   * `learning_pseudorandom_frequencies_lower`: If a sequence has empirical frequency `≥ p`
     along continuous-threshold subsequences with good feedback, then eventually
     `p - η < P (f i) (φ (f i))`.
3. **§4.6 Parametric Traders (`lem:param`), Occam Bounds (`thm:ob`), & Semimeasure Domination
   (`thm:dus`)**:
   * `kraft_occam_bounds`: Given any Kraft-weighted family of claims `(φ_k, wt_k)`
     (`∑ wt_k ≤ 1`, `0 ≤ wt_k`), there is a single uniform constant `C > 0` such that for
     every consistent `φ_k`, eventually `C * wt_k < P n (φ_k)` — unifying **Occam Bounds**
     (`wt_k = 2^{-κ(φ_k)}`) and **Domination of the Universal Semimeasure** (`wt_σ = M(σ)`).
4. **§4.11–§4.12 Expectations of Probabilities (`thm:epr`) & Weighted Self-Trust (`thm:st`)**:
   * `expectations_of_probabilities_upper` & `expectations_of_probabilities_lower`:
     `|P n (selfPrice n) - P n (X n)| < ε` eventually.
   * `self_trust`: `p * P n (Wclaim n) - ε < P n (Xw n)` eventually for
     `w_n = ctsIndGt δ (P (f n) (X n)) p`.
-/

namespace Rati.LogicalInduction

/-! ### §4.2 Persistence of Knowledge (`thm:perkno`) -/

section Persistence

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Least index `k ≤ n` whose price has spiked to `p k + ε ≤ P n (φ k)`, if any. -/
noncomputable def persistSpike (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n : ℕ) :
    Option ℕ :=
  letI := Classical.propDecidable
  if h : ∃ k, k ≤ n ∧ p k + ε ≤ P n (φ k) then some (Nat.find h) else none

omit [IsStrictOrderedRing R] in
theorem persistSpike_spec {P : Market Φ R} {φ : ℕ → Φ} {p : ℕ → R} {ε : R} {n k : ℕ}
    (h : persistSpike P φ p ε n = some k) :
    k ≤ n ∧ p k + ε ≤ P n (φ k) := by
  unfold persistSpike at h
  split_ifs at h with hex
  · cases h
    exact @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex

omit [IsStrictOrderedRing R] in
theorem persistSpike_some_of_exists {P : Market Φ R} {φ : ℕ → Φ} {p : ℕ → R} {ε : R} {n : ℕ}
    (hex : ∃ k, k ≤ n ∧ p k + ε ≤ P n (φ k)) :
    ∃ k, persistSpike P φ p ε n = some k := by
  unfold persistSpike
  split_ifs
  exact ⟨_, rfl⟩

/-- State of the spike-selling persistence trader (`thm:perkno`):
* `none`: flat; on day `n`, checks `persistSpike` for any `k ≤ n` with `p k + ε ≤ P n (φ k)`.
* `some k`: short `-1` share of `φ k`, waiting until `P n (φ k) ≤ p k + ε / 2` to cover. -/
noncomputable def persistSellState (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) :
    ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match persistSellState P φ p ε n with
    | none => persistSpike P φ p ε n
    | some k => if P n (φ k) ≤ p k + ε / 2 then none else some k

/-- Number of completed spike-sell round-trips through day `N`. -/
noncomputable def persistSellTrips (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    persistSellTrips P φ p ε n +
      match persistSellState P φ p ε (n + 1) with
      | some k => if P (n + 1) (φ k) ≤ p k + ε / 2 then 1 else 0
      | none => 0

/-- Sequential spike-selling trader for Persistence of Knowledge (`thm:perkno`). -/
noncomputable def persistSellTrader (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) :
    Trader Φ R :=
  fun n =>
    match persistSellState P φ p ε n with
    | none =>
      match persistSpike P φ p ε n with
      | some k => Finsupp.single (φ k) (-1)
      | none => 0
    | some k => if P n (φ k) ≤ p k + ε / 2 then Finsupp.single (φ k) 1 else 0

/-- Round-trip accounting invariant for `persistSellTrader`: each completed round-trip earns at
least `ε / 2`, and an open short on `some k` was entered at price `≥ p k + ε`. -/
theorem persistSell_profit_invariant (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (w : World) (N : ℕ) :
    (persistSellTrips P φ p ε N : R) * (ε / 2) +
        (match persistSellState P φ p ε (N + 1) with
          | some k => (p k + ε) - eval w (φ k)
          | none => 0) ≤
      worldProfit P eval (persistSellTrader P φ p ε) w N := by
  induction N with
  | zero =>
    rw [worldProfit_zero]
    simp only [persistSellTrips, persistSellState, Nat.cast_zero, zero_mul, zero_add,
      dayProfit, persistSellTrader]
    cases hsp : persistSpike P φ p ε 0 with
    | none => simp
    | some k =>
      rw [portfolioProfit_single]
      have hspec := (persistSpike_spec hsp).2
      linarith
  | succ N ih =>
    rw [worldProfit_succ]
    have htrips : (persistSellTrips P φ p ε (N + 1) : R) =
        (persistSellTrips P φ p ε N : R) +
          match persistSellState P φ p ε (N + 1) with
          | some k => if P (N + 1) (φ k) ≤ p k + ε / 2 then 1 else 0
          | none => 0 := by
      cases hst : persistSellState P φ p ε (N + 1) <;> simp [persistSellTrips, hst]
    have hnext : persistSellState P φ p ε (N + 2) =
        match persistSellState P φ p ε (N + 1) with
        | none => persistSpike P φ p ε (N + 1)
        | some k => if P (N + 1) (φ k) ≤ p k + ε / 2 then none else some k := rfl
    have hstep :
        (match persistSellState P φ p ε (N + 1) with
          | some k => if P (N + 1) (φ k) ≤ p k + ε / 2 then (1 : R) else 0
          | none => 0) * (ε / 2) +
        (match persistSellState P φ p ε (N + 2) with
          | some k => (p k + ε) - eval w (φ k)
          | none => 0) -
        (match persistSellState P φ p ε (N + 1) with
          | some k => (p k + ε) - eval w (φ k)
          | none => 0) ≤
        dayProfit P eval (persistSellTrader P φ p ε) w (N + 1) := by
      rw [hnext]
      unfold dayProfit persistSellTrader
      cases hst : persistSellState P φ p ε (N + 1) with
      | none =>
        dsimp only
        cases hsp : persistSpike P φ p ε (N + 1) with
        | none => simp
        | some k =>
          rw [portfolioProfit_single]
          have hspec := (persistSpike_spec hsp).2
          linarith
      | some k =>
        dsimp only
        by_cases hcov : P (N + 1) (φ k) ≤ p k + ε / 2
        · simp only [hcov, ↓reduceIte, one_mul, add_zero, portfolioProfit_single]
          linarith
        · simp [hcov]
    have h12 : N + 1 + 1 = N + 2 := rfl
    rw [h12, htrips]
    linarith

/-- **Persistence of Knowledge (`thm:perkno`, Upper Half)**:
If for every `k`, `P m (φ k)` eventually drops to `≤ p k + ε / 2` (e.g., `P_m (φ k) → p k`), and
`eval w (φ k) ≤ 1` with `0 ≤ p k`, then eventually `∀ m ≥ n, P m (φ n) < p n + ε`. -/
theorem persistence_of_knowledge_upper [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) (p : ℕ → R) {ε : R} (hε : 0 < ε)
    (hp0 : ∀ k, 0 ≤ p k)
    (hle1 : ∀ N, ∀ w ∈ W.atDay N, ∀ k, eval w (φ k) ≤ 1)
    (hlim : ∀ k N, ∃ m ≥ N, P m (φ k) ≤ p k + ε / 2)
    (hmem : persistSellTrader P φ p ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, P m (φ n) < p n + ε := by
  by_contra hnot
  push Not at hnot
  have hhalf : 0 < ε / 2 := div_pos hε (by norm_num)
  have hmono : ∀ m n, m ≤ n → persistSellTrips P φ p ε m ≤ persistSellTrips P φ p ε n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step n _ ih => exact le_trans ih (Nat.le_add_right _ _)
  have hfinish : ∀ n₁ k, 1 ≤ n₁ → persistSellState P φ p ε n₁ = some k →
      ∃ M ≥ n₁, persistSellTrips P φ p ε (n₁ - 1) + 1 ≤ persistSellTrips P φ p ε M := by
    intro n₁ k hn₁ hst
    obtain ⟨m, hm, hpm⟩ := hlim k n₁
    have hex : ∃ d : ℕ, P (n₁ + d) (φ k) ≤ p k + ε / 2 :=
      ⟨m - n₁, by rwa [Nat.add_sub_of_le hm]⟩
    classical
    let d := Nat.find hex
    have hd_spec : P (n₁ + d) (φ k) ≤ p k + ε / 2 := Nat.find_spec hex
    have hd_min : ∀ j < d, ¬ P (n₁ + j) (φ k) ≤ p k + ε / 2 := fun j hj => Nat.find_min hex hj
    have hstill : ∀ j ≤ d, persistSellState P φ p ε (n₁ + j) = some k := by
      intro j hj
      induction j with
      | zero => simpa using hst
      | succ j ih =>
        have hprev := ih (Nat.le_of_succ_le hj)
        have hnc := hd_min j (Nat.lt_of_succ_le hj)
        change (match persistSellState P φ p ε (n₁ + j) with
          | none => _
          | some r => if P (n₁ + j) (φ r) ≤ p r + ε / 2 then none else some r) = some k
        rw [hprev]; dsimp only
        exact ite_eq_right_iff.mpr (fun h => absurd h hnc)
    have hhold_cov := hstill d le_rfl
    obtain ⟨M, hM⟩ : ∃ M, n₁ + d = M + 1 := ⟨n₁ + d - 1, by omega⟩
    refine ⟨M + 1, by omega, ?_⟩
    have htrip_eq : persistSellTrips P φ p ε (M + 1) = persistSellTrips P φ p ε M + 1 := by
      rw [persistSellTrips, ← hM, hhold_cov]
      simp [hd_spec]
    rw [htrip_eq]
    exact Nat.add_le_add_right (hmono (n₁ - 1) M (by omega)) 1
  have htrips_unb : ∀ t : ℕ, ∃ N : ℕ, t ≤ persistSellTrips P φ p ε N := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ t ih =>
      rcases ih with ⟨N, hN⟩
      cases h0 : persistSellState P φ p ε (N + 1) with
      | some k =>
        obtain ⟨M, _, hM⟩ := hfinish (N + 1) k (Nat.succ_pos N) h0
        exact ⟨M, le_trans (Nat.add_le_add_right hN 1) (by simpa using hM)⟩
      | none =>
        obtain ⟨k, hk, m, hkm, hpm⟩ := hnot (N + 1)
        have hmN : N + 1 ≤ m := le_trans hk hkm
        have hreach : ∃ n₁ ≥ N + 1, ∃ k', persistSellState P φ p ε n₁ = some k' := by
          cases hsm : persistSellState P φ p ε m with
          | some k' => exact ⟨m, hmN, k', hsm⟩
          | none =>
            obtain ⟨k', hk'⟩ := persistSpike_some_of_exists (P := P) (φ := φ) (p := p) (ε := ε)
              (n := m) ⟨k, hkm, hpm⟩
            refine ⟨m + 1, Nat.le_trans hmN (Nat.le_succ m), k', ?_⟩
            change (match persistSellState P φ p ε m with
              | none => persistSpike P φ p ε m
              | some r => if P m (φ r) ≤ p r + ε / 2 then none else some r) = some k'
            rw [hsm]; exact hk'
        obtain ⟨n₁, hn₁, k', hst₁⟩ := hreach
        obtain ⟨M, _, hM⟩ := hfinish n₁ k' (by omega) hst₁
        exact ⟨M, le_trans (Nat.add_le_add_right (le_trans hN (hmono N (n₁ - 1) (by omega))) 1) hM⟩
  have hlo : BoundedBelowStream W eval P (persistSellTrader P φ p ε) := by
    refine ⟨1, fun N w hw => ?_⟩
    have hinv := persistSell_profit_invariant P eval φ p ε w N
    have htr : 0 ≤ (persistSellTrips P φ p ε N : R) * (ε / 2) :=
      mul_nonneg (Nat.cast_nonneg _) hhalf.le
    have hrem : -1 ≤ match persistSellState P φ p ε (N + 1) with
        | some k => (p k + ε) - eval w (φ k)
        | none => 0 := by
      cases persistSellState P φ p ε (N + 1) with
      | none => linarith
      | some k => linarith [hp0 k, hle1 N w hw k]
    linarith
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P (persistSellTrader P φ p ε) := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨t, ht⟩ := Archimedean.arch (M + 1) hhalf
    obtain ⟨N, hN⟩ := htrips_unb (t + 1)
    refine ⟨N, ?_⟩
    have hinv := persistSell_profit_invariant P eval φ p ε w₀ N
    have hrem : -1 ≤ match persistSellState P φ p ε (N + 1) with
        | some k => (p k + ε) - eval w₀ (φ k)
        | none => 0 := by
      cases persistSellState P φ p ε (N + 1) with
      | none => linarith
      | some k => linarith [hp0 k, hle1 N w₀ (W.limit_subset N hw₀) k]
    have ht' : M + 1 ≤ (t : R) * (ε / 2) := by rwa [nsmul_eq_mul] at ht
    have h1 : M + 1 < ((t + 1 : ℕ) : R) * (ε / 2) := by push_cast; linarith
    have h2 : ((t + 1 : ℕ) : R) * (ε / 2) ≤ (persistSellTrips P φ p ε N : R) * (ε / 2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hhalf.le
    linarith
  exact hLI _ hmem (exploitsStream_of_limit_unbounded hlo hhi)

/-- **Persistence of Knowledge (`thm:perkno`, Lower Half)**:
Dual of `persistence_of_knowledge_upper`: if `P m (φ k)` eventually rises to `≥ p k - ε / 2` and
`0 ≤ eval w (φ k)` with `p k ≤ 1`, then eventually `∀ m ≥ n, p n - ε < P m (φ n)`. -/
theorem persistence_of_knowledge_lower [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) (p : ℕ → R) {ε : R} (hε : 0 < ε)
    (hp1 : ∀ k, p k ≤ 1)
    (hge0 : ∀ N, ∀ w ∈ W.atDay N, ∀ k, 0 ≤ eval w (φ k))
    (hlim : ∀ k N, ∃ m ≥ N, p k - ε / 2 ≤ P m (φ k))
    (hmem : (fun n => -(persistSellTrader (fun m χ => 1 - P m χ) φ (fun k => 1 - p k) ε n)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, p n - ε < P m (φ n) := by
  let Pneg : Market Φ R := fun m χ => 1 - P m χ
  let evalNeg : World → Φ → R := fun w χ => 1 - eval w χ
  let pneg : ℕ → R := fun k => 1 - p k
  let Tneg := persistSellTrader Pneg φ pneg ε
  have hprof : ∀ w N, worldProfit P eval (fun n => -(Tneg n)) w N =
      worldProfit Pneg evalNeg Tneg w N := by
    intro w N
    unfold worldProfit
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold dayProfit
    rw [portfolioProfit_neg]
    unfold portfolioProfit Finsupp.sum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun χ _ => by dsimp [Pneg, evalNeg]; ring
  have hLI_neg : IsLogicalInductorStream W evalNeg {Tneg} Pneg := by
    intro T hT ⟨⟨B, hB⟩, hhi⟩
    rw [Set.mem_singleton_iff] at hT
    subst hT
    apply hLI (fun n => -(Tneg n)) hmem
    refine ⟨⟨B, fun N w hw => by rw [hprof]; exact hB N w hw⟩, fun M => ?_⟩
    obtain ⟨N, w, hw, hgt⟩ := hhi M
    exact ⟨N, w, hw, by rwa [hprof]⟩
  obtain ⟨N, hN⟩ := persistence_of_knowledge_upper hW hLI_neg φ pneg hε
    (fun k => by dsimp [pneg]; linarith [hp1 k])
    (fun N w hw k => by dsimp [evalNeg]; linarith [hge0 N w hw k])
    (fun k M => by
      obtain ⟨m, hm, hpm⟩ := hlim k M
      exact ⟨m, hm, by dsimp [Pneg, pneg]; linarith⟩)
    (Set.mem_singleton Tneg)
  refine ⟨N, fun n hn m hnm => ?_⟩
  have h := hN n hn m hnm
  dsimp [Pneg, pneg] at h
  linarith

/-- **Persistence of Knowledge (`thm:perkno`, Two-Sided)**:
If `P m (φ k)` visits the `ε / 2`-ball around `p k` arbitrarily late for every `k`, then
eventually `∀ m ≥ n, |P m (φ n) - p n| < ε`. -/
theorem persistence_of_knowledge [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) (p : ℕ → R) {ε : R} (hε : 0 < ε)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ k, 0 ≤ eval w (φ k) ∧ eval w (φ k) ≤ 1)
    (hlim : ∀ k N, ∃ m ≥ N, |P m (φ k) - p k| ≤ ε / 2)
    (hmem_hi : persistSellTrader P φ p ε ∈ 𝒯)
    (hmem_lo : (fun n =>
      -(persistSellTrader (fun m χ => 1 - P m χ) φ (fun k => 1 - p k) ε n)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, |P m (φ n) - p n| < ε := by
  obtain ⟨N₁, hN₁⟩ := persistence_of_knowledge_upper hW hLI φ p hε
    (fun k => (hp k).1) (fun N w hw k => (hbounds N w hw k).2)
    (fun k M => by
      obtain ⟨m, hm, hpm⟩ := hlim k M
      exact ⟨m, hm, by linarith [(abs_le.mp hpm).2]⟩)
    hmem_hi
  obtain ⟨N₂, hN₂⟩ := persistence_of_knowledge_lower hW hLI φ p hε
    (fun k => (hp k).2) (fun N w hw k => (hbounds N w hw k).1)
    (fun k M => by
      obtain ⟨m, hm, hpm⟩ := hlim k M
      exact ⟨m, hm, by linarith [(abs_le.mp hpm).1]⟩)
    hmem_lo
  refine ⟨max N₁ N₂, fun n hn m hnm => abs_lt.mpr ?_⟩
  constructor
  · linarith [hN₂ n (le_trans (le_max_right N₁ N₂) hn) m hnm]
  · linarith [hN₁ n (le_trans (le_max_left N₁ N₂) hn) m hnm]

end Persistence

/-! ### §4.3–§4.4 `ℚ`-Native Kelly Betting Wealth Growth & Feedback Unbiasedness (`thm:wub`) -/

section KellyFeedback

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]

omit [FloorRing R] in
/-- **Purely Algebraic Kelly Single-Step Bound (No `log`/`exp`/`ℝ`)**:
For any `x ≥ -1/2`, `t > 0`, and integer `z : ℤ` with `z * t ≤ x - 2 * x^2`,
we have `(1 + t) ^ z ≤ 1 + x`. -/
theorem one_add_zpow_le_one_add {x t : R} {z : ℤ}
    (hx_lo : -(1 / 2 : R) ≤ x) (ht : 0 < t)
    (hz : (z : R) * t ≤ x - 2 * x ^ 2) :
    (1 + t) ^ z ≤ 1 + x := by
  let y : R := x - 2 * x ^ 2
  have hprod : 1 ≤ (1 + x) * (1 - y) := by
    have hfact : (1 + x) * (1 - y) = 1 + x ^ 2 * (1 + 2 * x) := by dsimp [y]; ring
    rw [hfact]
    have hnn : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have h1y_pos : 0 < 1 - y := by
    by_contra hle
    push Not at hle
    have : (1 + x) * (1 - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1x_pos.le hle
    linarith
  have hinv_le : 1 / (1 - y) ≤ 1 + x := (div_le_iff₀ h1y_pos).mpr (by linarith)
  have h1t_pos : 0 < 1 + t := by linarith
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    have hnt : (n : R) * t ≤ y := by simpa using hz
    have hfrac_le : t / (1 + t) ≤ t := div_le_self ht.le (by linarith)
    have hfrac_le1 : t / (1 + t) ≤ 1 := (div_le_one h1t_pos).mpr (by linarith)
    have hbern : 1 - (n : R) * (t / (1 + t)) ≤ (1 - t / (1 + t)) ^ n := by
      have h := one_add_mul_le_pow (a := -(t / (1 + t))) (by linarith) n
      simpa [sub_eq_add_neg, mul_neg] using h
    have h1sub : 1 - t / (1 + t) = 1 / (1 + t) := by
      field_simp [ne_of_gt h1t_pos]
      ring
    rw [h1sub, one_div, inv_pow] at hbern
    have hle_inv : 1 - y ≤ ((1 + t) ^ n)⁻¹ := by
      have h1 : (n : R) * (t / (1 + t)) ≤ (n : R) * t :=
        mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg n)
      linarith
    have hpow_pos : 0 < (1 + t) ^ n := pow_pos h1t_pos n
    have hstep : (1 + t) ^ n ≤ 1 / (1 - y) := by
      rw [le_div_iff₀ h1y_pos]
      have h := mul_le_mul_of_nonneg_left hle_inv hpow_pos.le
      rwa [mul_inv_cancel₀ (ne_of_gt hpow_pos)] at h
    exact hstep.trans hinv_le
  | negSucc n =>
    simp only [zpow_negSucc]
    have hnt : -((n + 1 : ℕ) : R) * t ≤ y := by
      have hcast : ((Int.negSucc n : ℤ) : R) = -((n + 1 : ℕ) : R) := by
        simp [Int.cast_negSucc]
      rwa [hcast] at hz
    have hbern : 1 + ((n + 1 : ℕ) : R) * t ≤ (1 + t) ^ (n + 1) := by
      have h := one_add_mul_le_pow (a := t) (by linarith) (n + 1)
      simpa using h
    have hle_pow : 1 - y ≤ (1 + t) ^ (n + 1) := by linarith
    have hstep : ((1 + t) ^ (n + 1))⁻¹ ≤ 1 / (1 - y) := by
      rw [one_div]
      exact inv_anti₀ h1y_pos hle_pow
    exact hstep.trans hinv_le

/-- **Purely Algebraic Kelly Wealth Divergence Theorem (`ℚ`-Native, No `log`/`exp`/`ℝ`)**:
If `x j ≥ -1 / 2` for all `j` and the quadratic-penalized sum `∑_{j < k} (x j - 2 * (x j)^2)`
is unbounded above, then the multiplicative Kelly wealth `∏_{j < k} (1 + x j)` is unbounded
above! -/
theorem prod_one_add_unbounded_of_sum_unbounded
    {x : ℕ → R} (hx : ∀ j, -(1 / 2 : R) ≤ x j)
    (hunb : ∀ B : R, ∃ k : ℕ, B < ∑ j ∈ Finset.range k, (x j - 2 * (x j) ^ 2)) :
    ∀ M : R, ∃ k : ℕ, M < ∏ j ∈ Finset.range k, (1 + x j) := by
  intro M
  let B : R := max M 0 + 1
  obtain ⟨k, hk⟩ := hunb B
  refine ⟨k, ?_⟩
  let t : R := 1 / (2 * ((k + 1 : ℕ) : R))
  have hk1_pos : (0 : R) < ((k + 1 : ℕ) : R) := by positivity
  have ht : 0 < t := div_pos zero_lt_one (by linarith)
  have hkt : (k : R) * t ≤ 1 / 2 := by
    dsimp [t]
    rw [mul_one_div, div_le_iff₀ (by linarith : (0 : R) < 2 * ((k + 1 : ℕ) : R))]
    push_cast
    linarith
  let z : ℕ → ℤ := fun j => ⌊(x j - 2 * (x j) ^ 2) / t⌋
  have hz_le : ∀ j, (z j : R) * t ≤ x j - 2 * (x j) ^ 2 := fun j =>
    (le_div_iff₀ ht).mp (Int.floor_le _)
  have hz_gt : ∀ j, x j - 2 * (x j) ^ 2 - t < (z j : R) * t := by
    intro j
    have hlt := Int.lt_floor_add_one ((x j - 2 * (x j) ^ 2) / t)
    have h1 := (div_lt_iff₀ ht).mp hlt
    dsimp [z]
    linarith
  have hprod_ge : (1 + t) ^ (∑ j ∈ Finset.range k, z j) ≤ ∏ j ∈ Finset.range k, (1 + x j) := by
    have h1t_ne : (1 + t : R) ≠ 0 := ne_of_gt (by linarith)
    have hpow_sum : ∀ m,
        (1 + t) ^ (∑ j ∈ Finset.range m, z j) = ∏ j ∈ Finset.range m, (1 + t) ^ (z j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ, zpow_add₀ h1t_ne, ih]
    rw [hpow_sum k]
    have hprod_le : ∀ m,
        ∏ j ∈ Finset.range m, (1 + t) ^ (z j) ≤ ∏ j ∈ Finset.range m, (1 + x j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (one_add_zpow_le_one_add (hx m) ht (hz_le m))
          (zpow_nonneg (by linarith) _) (Finset.prod_nonneg fun j _ => by linarith [hx j])
    exact hprod_le k
  have hZ_mul : B - 1 / 2 < ((∑ j ∈ Finset.range k, z j : ℤ) : R) * t := by
    have hsum_gt : ∑ j ∈ Finset.range k, (x j - 2 * (x j) ^ 2 - t) ≤
        ∑ j ∈ Finset.range k, (z j : R) * t :=
      Finset.sum_le_sum fun j _ => (hz_gt j).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul] at hsum_gt
    rw [Int.cast_sum]
    linarith
  have hZ_pos : (0 : ℤ) ≤ ∑ j ∈ Finset.range k, z j := by
    have hposR : (0 : R) < ((∑ j ∈ Finset.range k, z j : ℤ) : R) * t := by
      have : (0 : R) ≤ max M 0 := le_max_right _ _
      dsimp [B] at hZ_mul
      linarith
    have hZ_R : (0 : R) < ((∑ j ∈ Finset.range k, z j : ℤ) : R) :=
      pos_of_mul_pos_left hposR ht.le
    exact_mod_cast hZ_R.le
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hZ_pos
  have hbern : 1 + (n : R) * t ≤ (1 + t) ^ n := by
    have h := one_add_mul_le_pow (a := t) (by linarith) n
    simpa using h
  have hZ_eq : (1 + t) ^ (∑ j ∈ Finset.range k, z j) = (1 + t) ^ n := by
    rw [hn, zpow_natCast]
  have hnt_gt : B - 1 / 2 < (n : R) * t := by
    have hcast : ((∑ j ∈ Finset.range k, z j : ℤ) : R) = (n : R) := by rw [hn]; simp
    rwa [← hcast]
  have hM_le : M ≤ max M 0 := le_max_left _ _
  dsimp [B] at hnt_gt
  linarith [hprod_ge, hZ_eq, hbern]

/-- Recursive Kelly wealth (`Wealth_i`, `arXiv:1609.03543` L4754) for feedback betting along a
strictly increasing schedule `f : ℕ → ℕ`. -/
def kellyWealth (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → R) (ε : R) : ℕ → R
  | 0 => 1
  | i + 1 =>
    kellyWealth P φ f wt ε i *
      (1 + ε * wt i * (P (f (i + 1)) (φ (f i)) - P (f i) (φ (f i))))

/-- Kelly bet size `β_i = ε * Wealth_i * wt_i` (`arXiv:1609.03543` L4752). -/
def kellyBet (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → R) (ε : R) (i : ℕ) : R :=
  ε * kellyWealth P φ f wt ε i * wt i

/-- Kelly-betting feedback trader (`arXiv:1609.03543` L4758): on day `f i`, buys `β_i` shares of
`φ (f i)`; on day `f (i + 1)`, closes the previous bet by selling `-β_i` shares of `φ (f i)`. -/
noncomputable def kellyTrader (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → R) (ε : R) :
    Trader Φ R :=
  fun n =>
    (∑ i ∈ (Finset.range (n + 1)).filter (fun i => f i = n),
      Finsupp.single (φ (f i)) (kellyBet P φ f wt ε i)) +
    (∑ i ∈ (Finset.range (n + 1)).filter (fun i => f (i + 1) = n),
      Finsupp.single (φ (f i)) (-kellyBet P φ f wt ε i))

omit [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R] in
theorem kellyWealth_eq_prod (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → R) (ε : R)
    (k : ℕ) :
    kellyWealth P φ f wt ε k =
      ∏ j ∈ Finset.range k,
        (1 + ε * wt j * (P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j)))) := by
  induction k with
  | zero => simp [kellyWealth]
  | succ k ih =>
    rw [kellyWealth, Finset.prod_range_succ, ih]

omit [FloorRing R] in
theorem kellyWealth_pos (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → R) {ε : R}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hwt : ∀ j, 0 ≤ wt j ∧ wt j ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1) (k : ℕ) :
    0 < kellyWealth P φ f wt ε k := by
  rw [kellyWealth_eq_prod]
  refine Finset.prod_pos fun j _ => ?_
  have hdiff : -1 ≤ P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j)) := by
    linarith [(hP (f (j + 1)) (φ (f j))).1, (hP (f j) (φ (f j))).2]
  have hmul : -(1 / 4 : R) ≤ ε * wt j * (P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))) := by
    have hεw : 0 ≤ ε * wt j := mul_nonneg hε0 (hwt j).1
    have hεw1 : ε * wt j ≤ 1 / 4 := by
      calc ε * wt j ≤ ε * 1 := mul_le_mul_of_nonneg_left (hwt j).2 hε0
        _ ≤ 1 / 4 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hdiff hεw
    linarith
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R] in
/-- Exact cumulative profit of `kellyTrader` on any day `N` with `f k ≤ N < f (k + 1)`:
all completed bets `0, ..., k - 1` cancel `eval w` identically and telescope to
`kellyWealth k - 1`, leaving only the single open bet `k`! -/
theorem worldProfit_kellyTrader_eq (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f) (wt : ℕ → R) (ε : R) (w : World)
    {k N : ℕ} (hlo : f k ≤ N) (hhi : N < f (k + 1)) :
    worldProfit P eval (kellyTrader P φ f wt ε) w N =
      (kellyWealth P φ f wt ε k - 1) +
        kellyBet P φ f wt ε k * (eval w (φ (f k)) - P (f k) (φ (f k))) := by
  have hdp_sum : ∀ (n : ℕ) (s : Finset ℕ) (g : ℕ → Portfolio Φ R),
      portfolioProfit P eval (∑ i ∈ s, g i) w n = ∑ i ∈ s, portfolioProfit P eval (g i) w n := by
    intro n s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]
  have hle_id : ∀ i, i ≤ f i := hf.id_le
  have hsum_open :
      ∑ n ∈ Finset.range (N + 1),
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => f i = n),
          kellyBet P φ f wt ε i * (eval w (φ (f i)) - P n (φ (f i))) =
      ∑ i ∈ Finset.range (k + 1),
        kellyBet P φ f wt ε i * (eval w (φ (f i)) - P (f i) (φ (f i))) := by
    have hstep : ∀ n ∈ Finset.range (N + 1),
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => f i = n),
          kellyBet P φ f wt ε i * (eval w (φ (f i)) - P n (φ (f i))) =
        ∑ i ∈ Finset.range (k + 1),
          if f i = n then kellyBet P φ f wt ε i * (eval w (φ (f i)) - P (f i) (φ (f i)))
          else 0 := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [← Finset.sum_filter]
      have hset : (Finset.range (n + 1)).filter (fun i => f i = n) =
          (Finset.range (k + 1)).filter (fun i => f i = n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hfi⟩
          have hlt : f i < f (k + 1) := by omega
          exact ⟨hf.lt_iff_lt.mp hlt, hfi⟩
        · rintro ⟨_, hfi⟩
          have := hle_id i
          exact ⟨by omega, hfi⟩
      rw [hset]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hfiN : f i ≤ N := le_trans (hf.monotone hik) hlo
    have hmem : f i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hfiN)
    rw [Finset.sum_ite_eq]
    simp [hmem]
  have hsum_close :
      ∑ n ∈ Finset.range (N + 1),
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => f (i + 1) = n),
          -kellyBet P φ f wt ε i * (eval w (φ (f i)) - P n (φ (f i))) =
      ∑ i ∈ Finset.range k,
        -kellyBet P φ f wt ε i * (eval w (φ (f i)) - P (f (i + 1)) (φ (f i))) := by
    have hstep : ∀ n ∈ Finset.range (N + 1),
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => f (i + 1) = n),
          -kellyBet P φ f wt ε i * (eval w (φ (f i)) - P n (φ (f i))) =
        ∑ i ∈ Finset.range k,
          if f (i + 1) = n then
            -kellyBet P φ f wt ε i * (eval w (φ (f i)) - P (f (i + 1)) (φ (f i)))
          else 0 := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [← Finset.sum_filter]
      have hset : (Finset.range (n + 1)).filter (fun i => f (i + 1) = n) =
          (Finset.range k).filter (fun i => f (i + 1) = n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hfi⟩
          have hlt : f (i + 1) < f (k + 1) := by omega
          have := hf.lt_iff_lt.mp hlt
          exact ⟨by omega, hfi⟩
        · rintro ⟨_, hfi⟩
          have := hle_id (i + 1)
          exact ⟨by omega, hfi⟩
      rw [hset]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hfiN : f (i + 1) ≤ N := le_trans (hf.monotone hik) hlo
    have hmem : f (i + 1) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hfiN)
    rw [Finset.sum_ite_eq]
    simp [hmem]
  have hwp : worldProfit P eval (kellyTrader P φ f wt ε) w N =
      (∑ n ∈ Finset.range (N + 1),
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => f i = n),
          kellyBet P φ f wt ε i * (eval w (φ (f i)) - P n (φ (f i)))) +
      (∑ n ∈ Finset.range (N + 1),
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => f (i + 1) = n),
          -kellyBet P φ f wt ε i * (eval w (φ (f i)) - P n (φ (f i)))) := by
    unfold worldProfit
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold dayProfit kellyTrader
    rw [portfolioProfit_add, hdp_sum, hdp_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => portfolioProfit_single ..
    · refine Finset.sum_congr rfl fun i _ => portfolioProfit_single ..
  rw [hwp, hsum_open, hsum_close, Finset.sum_range_succ]
  have htele :
      (∑ i ∈ Finset.range k,
        kellyBet P φ f wt ε i * (eval w (φ (f i)) - P (f i) (φ (f i)))) +
      (∑ i ∈ Finset.range k,
        -kellyBet P φ f wt ε i * (eval w (φ (f i)) - P (f (i + 1)) (φ (f i)))) =
      kellyWealth P φ f wt ε k - 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i ∈ Finset.range k,
        kellyBet P φ f wt ε i * (eval w (φ (f i)) - P (f i) (φ (f i))) +
        -kellyBet P φ f wt ε i * (eval w (φ (f i)) - P (f (i + 1)) (φ (f i))) =
        kellyWealth P φ f wt ε (i + 1) - kellyWealth P φ f wt ε i := by
      intro i _
      dsimp [kellyWealth, kellyBet]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (kellyWealth P φ f wt ε) k]
    simp [kellyWealth]
  rw [add_right_comm, htele]

omit [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R] in
theorem worldProfit_kellyTrader_lt_f0 (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f) (wt : ℕ → R) (ε : R) (w : World)
    {N : ℕ} (hN : N < f 0) :
    worldProfit P eval (kellyTrader P φ f wt ε) w N = 0 := by
  unfold worldProfit
  refine Finset.sum_eq_zero fun n hn => ?_
  have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have h0 : ∀ i, f i ≠ n := fun i h => by
    have := hf.monotone (Nat.zero_le i)
    omega
  unfold dayProfit kellyTrader
  have hs1 : (Finset.range (n + 1)).filter (fun i => f i = n) = ∅ := by
    ext i; simp [h0 i]
  have hs2 : (Finset.range (n + 1)).filter (fun i => f (i + 1) = n) = ∅ := by
    ext i; simp [h0 (i + 1)]
  rw [hs1, hs2]
  simp

/-- **Unbiasedness From Feedback (`thm:wub`, Lower Half — Full Convergence)**:
Suppose `f : ℕ → ℕ` is a strictly increasing feedback schedule, `wt : ℕ → R` is a `[0, 1]`-valued
divergent weighting (`∀ M, ∃ k, M < ∑_{j < k} wt j`), and `P` gets good feedback along `f`
(`∃ J, ∀ j ≥ J, truth (f j) - ε ≤ P (f (j + 1)) (φ (f j))` for `ε = min (δ / 4) (1 / 4)`).
Then eventually the weighted bias cannot stay `≤ -δ`, i.e.:
`∃ K, ∀ k ≥ K, -δ * (∑_{j < k} wt j) < ∑_{j < k} wt j * (P (f j) (φ (f j)) - truth (f j))`! -/
theorem kelly_unbiasedness_from_feedback_lower
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (wt truth : ℕ → R)
    (hwt : ∀ j, 0 ≤ wt j ∧ wt j ≤ 1)
    (hdiv : ∀ M : R, ∃ K : ℕ, M < ∑ j ∈ Finset.range K, wt j)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (htruth : ∀ n, 0 ≤ truth n ∧ truth n ≤ 1)
    {δ : R} (hδ : 0 < δ)
    (hfb : ∃ J : ℕ, ∀ j ≥ J,
      truth (f j) - min (δ / 4) (1 / 4) ≤ P (f (j + 1)) (φ (f j)))
    (hmem : kellyTrader P φ f wt (min (δ / 4) (1 / 4)) ∈ 𝒯) :
    ∃ K : ℕ, ∀ k ≥ K,
      -δ * (∑ j ∈ Finset.range k, wt j) <
        ∑ j ∈ Finset.range k, wt j * (P (f j) (φ (f j)) - truth (f j)) := by
  by_contra hnot
  push Not at hnot
  let ε : R := min (δ / 4) (1 / 4)
  have hε_pos : 0 < ε := lt_min (div_pos hδ (by norm_num)) (by norm_num)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  have hε_le_δ4 : ε ≤ δ / 4 := min_le_left _ _
  let T := kellyTrader P φ f wt ε
  -- Helper: every N ≥ f 0 lies in a unique interval [f k, f (k + 1))
  have hloc : ∀ N ≥ f 0, ∃ k, f k ≤ N ∧ N < f (k + 1) := by
    intro N hN
    have hex : ∃ m, N < f m := ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (hf.id_le (N + 1))⟩
    classical
    let m := Nat.find hex
    have hm_gt : N < f m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0] at hm_gt
      omega
    refine ⟨m - 1, ?_, ?_⟩
    · have hlt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
      exact not_lt.mp (Nat.find_min hex hlt)
    · rwa [Nat.sub_add_cancel hm_pos]
  -- Step 1: Downside bounded below by -1
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨1, fun N w hw => ?_⟩
    by_cases hN : N < f 0
    · rw [worldProfit_kellyTrader_lt_f0 P eval φ f hf wt ε w hN]; linarith
    · obtain ⟨k, hfk, hfk1⟩ := hloc N (not_lt.mp hN)
      rw [worldProfit_kellyTrader_eq P eval φ f hf wt ε w hfk hfk1]
      have hwk : 0 < kellyWealth P φ f wt ε k :=
        kellyWealth_pos P φ f wt hε_pos.le hε_le_quarter hwt hP k
      have hbet_nn : 0 ≤ kellyBet P φ f wt ε k :=
        mul_nonneg (mul_nonneg hε_pos.le hwk.le) (hwt k).1
      have hbet_le : kellyBet P φ f wt ε k ≤ kellyWealth P φ f wt ε k := by
        dsimp [kellyBet]
        calc ε * kellyWealth P φ f wt ε k * wt k
            ≤ (1 / 4) * kellyWealth P φ f wt ε k * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hε_le_quarter hwk.le) (hwt k).2
                (hwt k).1 (by linarith)
          _ ≤ kellyWealth P φ f wt ε k := by linarith
      have hdiff : -1 ≤ eval w (φ (f k)) - P (f k) (φ (f k)) := by
        linarith [(hbounds N w hw (φ (f k))).1, (hP (f k) (φ (f k))).2]
      have hopen : -kellyBet P φ f wt ε k ≤
          kellyBet P φ f wt ε k * (eval w (φ (f k)) - P (f k) (φ (f k))) := by
        have := mul_le_mul_of_nonneg_left hdiff hbet_nn
        linarith
      linarith
  -- Step 2: Kelly wealth is unbounded above via `prod_one_add_unbounded_of_sum_unbounded`!
  rcases hfb with ⟨J, hJ⟩
  let x : ℕ → R := fun j => ε * wt j * (P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j)))
  have hx_ge : ∀ j, -(1 / 2 : R) ≤ x j := by
    intro j
    have hdiff : -1 ≤ P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j)) := by
      linarith [(hP (f (j + 1)) (φ (f j))).1, (hP (f j) (φ (f j))).2]
    have hεw : 0 ≤ ε * wt j := mul_nonneg hε_pos.le (hwt j).1
    have hεw1 : ε * wt j ≤ 1 / 4 := by
      calc ε * wt j ≤ ε * 1 := mul_le_mul_of_nonneg_left (hwt j).2 hε_pos.le
        _ ≤ 1 / 4 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hdiff hεw
    dsimp [x]
    linarith
  have hsum_unb : ∀ B : R, ∃ k : ℕ, B < ∑ j ∈ Finset.range k, (x j - 2 * (x j) ^ 2) := by
    intro B
    -- Prefix slack over `j < J`: each term differs by at most `2 * ε ≤ 1`
    let C : R := (J : R) * (2 * ε)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
    obtain ⟨K₀, hK₀⟩ := hdiv ((max B 0 + C) / ε ^ 2)
    obtain ⟨k, hk_ge, hbias⟩ := hnot (max K₀ J)
    have hk_K₀ : K₀ ≤ k := le_trans (le_max_left K₀ J) hk_ge
    have hk_J : J ≤ k := le_trans (le_max_right K₀ J) hk_ge
    refine ⟨k, ?_⟩
    -- Per-term lower bound for `j ≥ J` and for `j < J`:
    have hterm_ge : ∀ j,
        ε * wt j * ((P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))) - 2 * ε) ≤
        x j - 2 * (x j) ^ 2 := by
      intro j
      have hsq_le : (x j) ^ 2 ≤ ε ^ 2 * wt j := by
        have hdiff_abs : |P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [(hP (f (j + 1)) (φ (f j))).1, (hP (f (j + 1)) (φ (f j))).2,
            (hP (f j) (φ (f j))).1, (hP (f j) (φ (f j))).2]
        have hdiff_sq : (P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j)))]
        have hwt_sq : (wt j) ^ 2 ≤ wt j := by nlinarith [(hwt j).1, (hwt j).2]
        have hfact : (x j) ^ 2 =
            ε ^ 2 * (wt j) ^ 2 * (P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))) ^ 2 := by
          dsimp [x]; ring
        rw [hfact]
        calc ε ^ 2 * (wt j) ^ 2 * (P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))) ^ 2
            ≤ ε ^ 2 * (wt j) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hdiff_sq (mul_nonneg (sq_nonneg ε) (sq_nonneg _))
          _ = ε ^ 2 * (wt j) ^ 2 := mul_one _
          _ ≤ ε ^ 2 * wt j := mul_le_mul_of_nonneg_left hwt_sq (sq_nonneg ε)
      dsimp [x] at hsq_le ⊢
      linarith
    have hsum1 :
        ∑ j ∈ Finset.range k,
          ε * wt j * ((P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))) - 2 * ε) ≤
        ∑ j ∈ Finset.range k, (x j - 2 * (x j) ^ 2) :=
      Finset.sum_le_sum fun j _ => hterm_ge j
    -- Compare `P (f (j + 1)) (φ (f j))` to `truth (f j) - ε`:
    have hsum2 :
        ∑ j ∈ Finset.range k,
          (ε * wt j * ((truth (f j) - P (f j) (φ (f j))) - 3 * ε) -
            if j < J then 2 * ε else 0) ≤
        ∑ j ∈ Finset.range k,
          ε * wt j * ((P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))) - 2 * ε) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hεw : 0 ≤ ε * wt j := mul_nonneg hε_pos.le (hwt j).1
      split_ifs with hj
      · have hdiff : truth (f j) - ε - P (f (j + 1)) (φ (f j)) ≤ 2 := by
          linarith [(htruth (f j)).2, (hP (f (j + 1)) (φ (f j))).1]
        have h1 : ε * wt j * (truth (f j) - ε - P (f (j + 1)) (φ (f j))) ≤ 2 * ε := by
          have hwt_le1 : ε * wt j ≤ ε := by
            calc ε * wt j ≤ ε * 1 := mul_le_mul_of_nonneg_left (hwt j).2 hε_pos.le
              _ = ε := mul_one _
          have ha := mul_le_mul_of_nonneg_left hdiff hεw
          linarith
        linarith
      · have hfb_j := hJ j (not_lt.mp hj)
        have h1 := mul_le_mul_of_nonneg_left (by linarith :
          (truth (f j) - P (f j) (φ (f j))) - 3 * ε ≤
          (P (f (j + 1)) (φ (f j)) - P (f j) (φ (f j))) - 2 * ε) hεw
        linarith
    have hpen_le : ∑ j ∈ Finset.range k, (if j < J then 2 * ε else 0) ≤ C := by
      rw [← Finset.sum_filter]
      have hsub : (Finset.range k).filter (fun j => j < J) = Finset.range J := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hk_J, h⟩⟩
      rw [hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmain_eq :
        ∑ j ∈ Finset.range k, ε * wt j * ((truth (f j) - P (f j) (φ (f j))) - 3 * ε) =
        ε * (-(∑ j ∈ Finset.range k, wt j * (P (f j) (φ (f j)) - truth (f j))) -
          3 * ε * ∑ j ∈ Finset.range k, wt j) := by
      rw [mul_sub, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hwt_ge : ∑ j ∈ Finset.range K₀, wt j ≤ ∑ j ∈ Finset.range k, wt j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_K₀) (fun j _ _ => (hwt j).1)
    have hwt_nn : 0 ≤ ∑ j ∈ Finset.range k, wt j := Finset.sum_nonneg fun j _ => (hwt j).1
    have hbias' : 4 * ε * ∑ j ∈ Finset.range k, wt j ≤
        -(∑ j ∈ Finset.range k, wt j * (P (f j) (φ (f j)) - truth (f j))) := by
      have : 4 * ε ≤ δ := by linarith
      have := mul_le_mul_of_nonneg_right this hwt_nn
      linarith
    have hmain_ge : ε ^ 2 * ∑ j ∈ Finset.range k, wt j ≤
        ∑ j ∈ Finset.range k, ε * wt j * ((truth (f j) - P (f j) (φ (f j))) - 3 * ε) := by
      rw [hmain_eq]
      have h1 : ε * ∑ j ∈ Finset.range k, wt j ≤
          -(∑ j ∈ Finset.range k, wt j * (P (f j) (φ (f j)) - truth (f j))) -
            3 * ε * ∑ j ∈ Finset.range k, wt j := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
      linarith
    have hdiv_gt : max B 0 + C < ε ^ 2 * ∑ j ∈ Finset.range k, wt j := by
      have h1 : (max B 0 + C) / ε ^ 2 < ∑ j ∈ Finset.range k, wt j := lt_of_lt_of_le hK₀ hwt_ge
      have h2 := (div_lt_iff₀ hε2).mp h1
      linarith
    rw [Finset.sum_sub_distrib] at hsum2
    have hB_le : B ≤ max B 0 := le_max_left B 0
    linarith
  have hwealth_unb := prod_one_add_unbounded_of_sum_unbounded hx_ge hsum_unb
  -- Step 3: Unbounded above in any limit world `w₀ ∈ W.limit`!
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨k, hk⟩ := hwealth_unb ((4 / 3 : R) * (max M 0 + 1))
    refine ⟨f k, ?_⟩
    rw [worldProfit_kellyTrader_eq P eval φ f hf wt ε w₀ le_rfl (hf (Nat.lt_succ_self k))]
    have hwk_eq : kellyWealth P φ f wt ε k = ∏ j ∈ Finset.range k, (1 + x j) :=
      kellyWealth_eq_prod P φ f wt ε k
    have hwk_pos : 0 < kellyWealth P φ f wt ε k :=
      kellyWealth_pos P φ f wt hε_pos.le hε_le_quarter hwt hP k
    have hbet_nn : 0 ≤ kellyBet P φ f wt ε k :=
      mul_nonneg (mul_nonneg hε_pos.le hwk_pos.le) (hwt k).1
    have hbet_le : kellyBet P φ f wt ε k ≤ (1 / 4 : R) * kellyWealth P φ f wt ε k := by
      dsimp [kellyBet]
      calc ε * kellyWealth P φ f wt ε k * wt k
          ≤ (1 / 4) * kellyWealth P φ f wt ε k * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hε_le_quarter hwk_pos.le) (hwt k).2
              (hwt k).1 (by linarith)
        _ = (1 / 4) * kellyWealth P φ f wt ε k := mul_one _
    have hdiff : -1 ≤ eval w₀ (φ (f k)) - P (f k) (φ (f k)) := by
      linarith [(hbounds (f k) w₀ (W.limit_subset (f k) hw₀) (φ (f k))).1, (hP (f k) (φ (f k))).2]
    have hopen : -kellyBet P φ f wt ε k ≤
        kellyBet P φ f wt ε k * (eval w₀ (φ (f k)) - P (f k) (φ (f k))) := by
      have := mul_le_mul_of_nonneg_left hdiff hbet_nn
      linarith
    have hM_le : M ≤ max M 0 := le_max_left M 0
    rw [← hwk_eq] at hk
    linarith
  exact hLI T hmem (exploitsStream_of_limit_unbounded hlo hhi)

/-- **Unbiasedness From Feedback (`thm:wub`, Upper Half — Full Convergence)**:
Dual of `kelly_unbiasedness_from_feedback_lower`: eventually the weighted bias cannot stay `≥ δ`. -/
theorem kelly_unbiasedness_from_feedback_upper
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (wt truth : ℕ → R)
    (hwt : ∀ j, 0 ≤ wt j ∧ wt j ≤ 1)
    (hdiv : ∀ M : R, ∃ K : ℕ, M < ∑ j ∈ Finset.range K, wt j)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (htruth : ∀ n, 0 ≤ truth n ∧ truth n ≤ 1)
    {δ : R} (hδ : 0 < δ)
    (hfb : ∃ J : ℕ, ∀ j ≥ J,
      P (f (j + 1)) (φ (f j)) ≤ truth (f j) + min (δ / 4) (1 / 4))
    (hmem : (fun n =>
      -(kellyTrader (fun m χ => 1 - P m χ) φ f wt (min (δ / 4) (1 / 4)) n)) ∈ 𝒯) :
    ∃ K : ℕ, ∀ k ≥ K,
      ∑ j ∈ Finset.range k, wt j * (P (f j) (φ (f j)) - truth (f j)) <
        δ * (∑ j ∈ Finset.range k, wt j) := by
  let Pneg : Market Φ R := fun m χ => 1 - P m χ
  let evalNeg : World → Φ → R := fun w χ => 1 - eval w χ
  let truthNeg : ℕ → R := fun n => 1 - truth n
  let Tneg := kellyTrader Pneg φ f wt (min (δ / 4) (1 / 4))
  have hprof : ∀ w N, worldProfit P eval (fun n => -(Tneg n)) w N =
      worldProfit Pneg evalNeg Tneg w N := by
    intro w N
    unfold worldProfit
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold dayProfit
    rw [portfolioProfit_neg]
    unfold portfolioProfit Finsupp.sum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun χ _ => by dsimp [Pneg, evalNeg]; ring
  have hLI_neg : IsLogicalInductorStream W evalNeg {Tneg} Pneg := by
    intro T hT ⟨⟨B, hB⟩, hhi⟩
    rw [Set.mem_singleton_iff] at hT
    subst hT
    apply hLI (fun n => -(Tneg n)) hmem
    refine ⟨⟨B, fun N w hw => by rw [hprof]; exact hB N w hw⟩, fun M => ?_⟩
    obtain ⟨N, w, hw, hgt⟩ := hhi M
    exact ⟨N, w, hw, by rwa [hprof]⟩
  obtain ⟨K, hK⟩ := kelly_unbiasedness_from_feedback_lower hW hLI_neg φ f hf wt truthNeg
    hwt hdiv
    (fun n χ => by dsimp [Pneg]; constructor <;> linarith [(hP n χ).1, (hP n χ).2])
    (fun N w hw χ => by
      dsimp [evalNeg]; constructor <;> linarith [(hbounds N w hw χ).1, (hbounds N w hw χ).2])
    (fun n => by dsimp [truthNeg]; constructor <;> linarith [(htruth n).1, (htruth n).2])
    hδ
    (by
      rcases hfb with ⟨J, hJ⟩
      exact ⟨J, fun j hj => by dsimp [Pneg, truthNeg]; linarith [hJ j hj]⟩)
    (Set.mem_singleton Tneg)
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  have heq : ∑ j ∈ Finset.range k, wt j * (Pneg (f j) (φ (f j)) - truthNeg (f j)) =
      -(∑ j ∈ Finset.range k, wt j * (P (f j) (φ (f j)) - truth (f j))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [Pneg, truthNeg]; ring
  rw [heq] at h
  linarith

/-- **Learning Pseudorandom Frequencies (§4.4, Lower Bound)**:
If a sequence `(φ (f j))` has empirical frequency `≥ p - η / 4` along the continuous-threshold
subsequence `wt j = ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2)` whenever that subsequence
diverges, and `P` gets good feedback along `f`, then eventually `p - η < P (f j) (φ (f j))`! -/
theorem learning_pseudorandom_frequencies_lower [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (truth : ℕ → R) (p η : R) (hη : 0 < η)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (htruth : ∀ n, 0 ≤ truth n ∧ truth n ≤ 1)
    (hfb : ∃ J : ℕ, ∀ j ≥ J,
      truth (f j) - min (η / 16) (1 / 4) ≤ P (f (j + 1)) (φ (f j)))
    (hpseudo :
      let wt : ℕ → R := fun j => ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2)
      (∀ M : R, ∃ K : ℕ, M < ∑ j ∈ Finset.range K, wt j) →
      ∀ K : ℕ, ∃ k ≥ K,
        (p - η / 4) * (∑ j ∈ Finset.range k, wt j) ≤
          ∑ j ∈ Finset.range k, wt j * truth (f j))
    (hmem :
      kellyTrader P φ f
        (fun j => ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2))
        (min (η / 16) (1 / 4)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ j ≥ N, p - η < P (f j) (φ (f j)) := by
  by_contra hnot
  push Not at hnot
  let wt : ℕ → R := fun j => ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2)
  have hhalf : 0 < η / 2 := div_pos hη (by norm_num)
  have hwt_bounds : ∀ j, 0 ≤ wt j ∧ wt j ≤ 1 := fun j =>
    ⟨ctsIndGt_nonneg .., ctsIndGt_le_one ..⟩
  -- Infinitely many indices have `P (f j) (φ (f j)) ≤ p - η`, where `wt j = 1`, so `wt` diverges!
  have hdiv : ∀ M : R, ∃ K : ℕ, M < ∑ j ∈ Finset.range K, wt j := by
    intro M
    obtain ⟨t, ht⟩ := Archimedean.arch (max M 0 + 1) (zero_lt_one : (0 : R) < 1)
    have hcount : ∀ m : ℕ, ∃ K : ℕ, (m : R) ≤ ∑ j ∈ Finset.range K, wt j := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        rcases ih with ⟨K, hK⟩
        obtain ⟨j, hjK, hpj⟩ := hnot K
        refine ⟨j + 1, ?_⟩
        have hwt1 : wt j = 1 := by
          dsimp [wt, ctsIndLt]
          exact ctsIndGt_eq_one_of_ge hhalf (by linarith)
        have hsub : ∑ i ∈ Finset.range K, wt i + wt j ≤ ∑ i ∈ Finset.range (j + 1), wt i := by
          rw [Finset.sum_range_succ]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjK)
            (fun i _ _ => (hwt_bounds i).1)
          linarith
        push_cast
        linarith
    obtain ⟨K, hK⟩ := hcount t
    refine ⟨K, ?_⟩
    have ht' : max M 0 + 1 ≤ (t : R) := by simpa [nsmul_eq_mul] using ht
    have hM_le : M ≤ max M 0 := le_max_left M 0
    linarith
  have hδ : 0 < η / 4 := div_pos hη (by norm_num)
  have hδ4 : (η / 4) / 4 = η / 16 := by ring
  obtain ⟨K, hK⟩ := kelly_unbiasedness_from_feedback_lower hW hLI φ f hf wt truth
    hwt_bounds hdiv hP hbounds htruth hδ (by simpa [hδ4] using hfb) (by simpa [hδ4] using hmem)
  obtain ⟨k, hkK, hfreq⟩ := hpseudo hdiv K
  have hbias := hK k hkK
  -- On every `j`, `wt j * P (f j) (φ (f j)) ≤ wt j * (p - η / 2)`!
  have hsum_P : ∑ j ∈ Finset.range k, wt j * P (f j) (φ (f j)) ≤
      (p - η / 2) * ∑ j ∈ Finset.range k, wt j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hpos : 0 < wt j
    · have hlt := lt_of_ctsIndGt_pos hhalf (by simpa [wt, ctsIndLt] using hpos)
      have := mul_le_mul_of_nonneg_left hlt.le (hwt_bounds j).1
      linarith
    · have hz : wt j = 0 := le_antisymm (not_lt.mp hpos) (hwt_bounds j).1
      simp [hz]
  have hdiff_le : ∑ j ∈ Finset.range k, wt j * (P (f j) (φ (f j)) - truth (f j)) ≤
      -(η / 4) * ∑ j ∈ Finset.range k, wt j := by
    have hsplit : ∑ j ∈ Finset.range k, wt j * (P (f j) (φ (f j)) - truth (f j)) =
        (∑ j ∈ Finset.range k, wt j * P (f j) (φ (f j))) -
        (∑ j ∈ Finset.range k, wt j * truth (f j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    linarith
  linarith

end KellyFeedback

/-! ### §4.6 Parametric Traders, Occam Bounds (`thm:ob`), & Semimeasure Domination (`thm:dus`) -/

section ParametricOccam

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Whether claim `k` already dipped to `≤ c * wt k` on some day `m ∈ [start, n)`. -/
def occamTriggeredBefore (P : Market Φ R) (φ : ℕ → Φ) (wt : ℕ → R) (c : R)
    (k start n : ℕ) : Prop :=
  ∃ m, start ≤ m ∧ m < n ∧ P m (φ k) ≤ c * wt k

/-- One-shot Occam buyer for claim `k` starting at day `start`: buys `1 / c` shares of `φ k`
on the *first* day `n ≥ start` where `P n (φ k) ≤ c * wt k`. -/
noncomputable def occamSingleTrader (P : Market Φ R) (φ : ℕ → Φ) (wt : ℕ → R) (c : R)
    (k start : ℕ) : Trader Φ R :=
  fun n =>
    letI := Classical.propDecidable
    if start ≤ n ∧ P n (φ k) ≤ c * wt k ∧ ¬ occamTriggeredBefore P φ wt c k start n then
      Finsupp.single (φ k) (1 / c)
    else 0

/-- Parametric mixture across all `k ≤ n` starting at `max k start`. -/
noncomputable def occamMixTrader (P : Market Φ R) (φ : ℕ → Φ) (wt : ℕ → R) (c : R)
    (start : ℕ) : Trader Φ R :=
  fun n => ∑ k ∈ Finset.range (n + 1), occamSingleTrader P φ wt c k (max k start) n

/-- Geometric universal mixture across all threshold scales `c_m = (1 / 2) ^ (2 * m + 2)`,
weighted by `(1 / 2) ^ (m + 1)` and starting scale `m` on day `m`. -/
noncomputable def universalOccamTrader (P : Market Φ R) (φ : ℕ → Φ) (wt : ℕ → R) : Trader Φ R :=
  fun n =>
    ∑ m ∈ Finset.range (n + 1),
      ((1 / 2 : R)) ^ (m + 1) • occamMixTrader P φ wt (((1 / 2 : R)) ^ (2 * m + 2)) m n

/-- **Single-Claim Occam Accounting (Downside)**: `occamSingleTrader` fires at most once, so on
every nonnegative world `eval w (φ k) ≥ 0` its cumulative profit is always `≥ -wt k`. -/
theorem occamSingle_profit_ge (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (wt : ℕ → R) {c : R} (hc : 0 < c) (k start : ℕ) (w : World)
    (hnn : 0 ≤ eval w (φ k)) (hwt : 0 ≤ wt k) (N : ℕ) :
    -wt k ≤ worldProfit P eval (occamSingleTrader P φ wt c k start) w N := by
  classical
  let trig (n : ℕ) : Prop :=
    start ≤ n ∧ P n (φ k) ≤ c * wt k ∧ ¬ occamTriggeredBefore P φ wt c k start n
  have huniq : ∀ n₁ n₂, trig n₁ → trig n₂ → n₁ = n₂ := by
    intro n₁ n₂ h1 h2
    rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
    · exact absurd ⟨n₁, h1.1, hlt, h1.2.1⟩ h2.2.2
    · exact heq
    · exact absurd ⟨n₂, h2.1, hgt, h2.2.1⟩ h1.2.2
  have hsum : worldProfit P eval (occamSingleTrader P φ wt c k start) w N =
      ∑ n ∈ (Finset.range (N + 1)).filter trig, (1 / c) * (eval w (φ k) - P n (φ k)) := by
    unfold worldProfit
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold dayProfit occamSingleTrader
    split_ifs <;> simp
  rw [hsum]
  by_cases hne : ((Finset.range (N + 1)).filter trig).Nonempty
  · rcases hne with ⟨n₀, hn₀⟩
    have hsing : (Finset.range (N + 1)).filter trig = {n₀} := by
      ext n
      simp only [Finset.mem_singleton]
      exact ⟨fun hn => huniq n n₀ (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hn₀).2,
        fun heq => heq ▸ hn₀⟩
    rw [hsing, Finset.sum_singleton]
    have hp : P n₀ (φ k) ≤ c * wt k := (Finset.mem_filter.mp hn₀).2.2.1
    have hdiv : (1 / c) * P n₀ (φ k) ≤ wt k := by
      rw [one_div_mul_eq_div, div_le_iff₀ hc]
      linarith
    have hev : 0 ≤ (1 / c) * eval w (φ k) := mul_nonneg (div_nonneg zero_le_one hc.le) hnn
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

/-- **Single-Claim Occam Accounting (Triggered Upside)**: Once `P m (φ k) ≤ c * wt k` for some
`m ∈ [start, N]`, in a world with `eval w (φ k) = 1` cumulative profit is `≥ 1 / c - wt k`! -/
theorem occamSingle_profit_triggered (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (wt : ℕ → R) {c : R} (hc : 0 < c) (k start : ℕ) (w : World)
    (hw1 : eval w (φ k) = 1) {m N : ℕ} (hsm : start ≤ m) (hmN : m ≤ N)
    (hpm : P m (φ k) ≤ c * wt k) :
    1 / c - wt k ≤ worldProfit P eval (occamSingleTrader P φ wt c k start) w N := by
  classical
  have hex : ∃ n, start ≤ n ∧ P n (φ k) ≤ c * wt k := ⟨m, hsm, hpm⟩
  let n₀ := Nat.find hex
  have hn₀_spec : start ≤ n₀ ∧ P n₀ (φ k) ≤ c * wt k := Nat.find_spec hex
  have hn₀_le : n₀ ≤ m := Nat.find_min' hex ⟨hsm, hpm⟩
  have hn₀_not_before : ¬ occamTriggeredBefore P φ wt c k start n₀ := by
    rintro ⟨j, hsj, hjn, hpj⟩
    exact Nat.find_min hex hjn ⟨hsj, hpj⟩
  let trig (n : ℕ) : Prop :=
    start ≤ n ∧ P n (φ k) ≤ c * wt k ∧ ¬ occamTriggeredBefore P φ wt c k start n
  have huniq : ∀ n₁ n₂, trig n₁ → trig n₂ → n₁ = n₂ := by
    intro n₁ n₂ h1 h2
    rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
    · exact absurd ⟨n₁, h1.1, hlt, h1.2.1⟩ h2.2.2
    · exact heq
    · exact absurd ⟨n₂, h2.1, hgt, h2.2.1⟩ h1.2.2
  have hn₀_mem : n₀ ∈ (Finset.range (N + 1)).filter trig := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hn₀_spec.1, hn₀_spec.2, hn₀_not_before⟩
  have hsing : (Finset.range (N + 1)).filter trig = {n₀} := by
    ext n
    simp only [Finset.mem_singleton]
    exact ⟨fun hn =>
      huniq n n₀ (Finset.mem_filter.mp hn).2 ⟨hn₀_spec.1, hn₀_spec.2, hn₀_not_before⟩,
      fun heq => heq ▸ hn₀_mem⟩
  have hsum : worldProfit P eval (occamSingleTrader P φ wt c k start) w N =
      ∑ n ∈ (Finset.range (N + 1)).filter trig, (1 / c) * (eval w (φ k) - P n (φ k)) := by
    unfold worldProfit
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold dayProfit occamSingleTrader
    split_ifs <;> simp
  rw [hsum, hsing, Finset.sum_singleton, hw1]
  have hdiv : (1 / c) * P n₀ (φ k) ≤ wt k := by
    rw [one_div_mul_eq_div, div_le_iff₀ hc]
    linarith [hn₀_spec.2]
  linarith

/-- **Unified Occam Bounds & Semimeasure Domination (`thm:ob`, `thm:dus`, `arXiv:1609.03543`)**:
For any Kraft-weighted family of claims `(φ k, wt k)` (`0 ≤ wt k`, `∑_{k ≤ N} wt k ≤ 1`), there
exists a **single uniform constant `C > 0`** such that for EVERY `k` with a consistent world
`w* ∈ W.limit` (`eval w* (φ k) = 1`), eventually `C * wt k < P n (φ k)`!
* Instantiate `wt k := (1 / 2) ^ (κ k)` → **Occam Bounds (`thm:ob`)**.
* Instantiate `wt σ := M σ` → **Domination of the Universal Semimeasure (`thm:dus`)**. -/
theorem kraft_occam_bounds [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) (wt : ℕ → R)
    (hwt_nn : ∀ k, 0 ≤ wt k)
    (hkraft : ∀ N, ∑ k ∈ Finset.range (N + 1), wt k ≤ 1)
    (hnn : ∀ N, ∀ w ∈ W.atDay N, ∀ k, 0 ≤ eval w (φ k))
    (hmem : universalOccamTrader P φ wt ∈ 𝒯) :
    ∃ C : R, 0 < C ∧ ∀ k, (∃ w ∈ W.limit, eval w (φ k) = 1) →
      ∃ N : ℕ, ∀ n ≥ N, C * wt k < P n (φ k) := by
  have hdp_sum : ∀ (n : ℕ) (s : Finset ℕ) (g : ℕ → Portfolio Φ R) (w : World),
      portfolioProfit P eval (∑ i ∈ s, g i) w n = ∑ i ∈ s, portfolioProfit P eval (g i) w n := by
    intro n s g w
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]
  have hmix_profit : ∀ (c : R) (start : ℕ) (w : World) (N : ℕ),
      worldProfit P eval (occamMixTrader P φ wt c start) w N =
        ∑ k ∈ Finset.range (N + 1),
          worldProfit P eval (occamSingleTrader P φ wt c k (max k start)) w N := by
    intro c start w N
    unfold worldProfit
    have hstep : ∀ n ∈ Finset.range (N + 1),
        dayProfit P eval (occamMixTrader P φ wt c start) w n =
          ∑ k ∈ Finset.range (N + 1),
            dayProfit P eval (occamSingleTrader P φ wt c k (max k start)) w n := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      unfold dayProfit occamMixTrader
      rw [hdp_sum]
      symm
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hnN 1)]
      have hzero : ∑ k ∈ Finset.Ico (n + 1) (N + 1),
          portfolioProfit P eval (occamSingleTrader P φ wt c k (max k start) n) w n = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnk : ¬ max k start ≤ n := by have := (Finset.mem_Ico.mp hk).1; omega
        simp [occamSingleTrader, hnk]
      rw [hzero, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have huniv_profit : ∀ (w : World) (N : ℕ),
      worldProfit P eval (universalOccamTrader P φ wt) w N =
        ∑ m ∈ Finset.range (N + 1),
          ((1 / 2 : R)) ^ (m + 1) *
            worldProfit P eval (occamMixTrader P φ wt (((1 / 2 : R)) ^ (2 * m + 2)) m) w N := by
    intro w N
    unfold worldProfit
    have hstep : ∀ n ∈ Finset.range (N + 1),
        dayProfit P eval (universalOccamTrader P φ wt) w n =
          ∑ m ∈ Finset.range (N + 1),
            ((1 / 2 : R)) ^ (m + 1) *
              dayProfit P eval (occamMixTrader P φ wt (((1 / 2 : R)) ^ (2 * m + 2)) m) w n := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      unfold dayProfit universalOccamTrader
      rw [hdp_sum]
      symm
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hnN 1)]
      have hzero : ∑ m ∈ Finset.Ico (n + 1) (N + 1),
          ((1 / 2 : R)) ^ (m + 1) *
            portfolioProfit P eval
              (occamMixTrader P φ wt (((1 / 2 : R)) ^ (2 * m + 2)) m n) w n = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hnm : n < m := (Finset.mem_Ico.mp hm).1
        have hmix0 : occamMixTrader P φ wt (((1 / 2 : R)) ^ (2 * m + 2)) m n = 0 := by
          unfold occamMixTrader
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnotle : ¬ max k m ≤ n := by omega
          simp [occamSingleTrader, hnotle]
        rw [hmix0, portfolioProfit_zero, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [portfolioProfit_smul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
  have hmix_ge : ∀ (c : R) (_ : 0 < c) (start N : ℕ) (w : World), w ∈ W.atDay N →
      (-1 : R) ≤ worldProfit P eval (occamMixTrader P φ wt c start) w N := by
    intro c hc start N w hw
    rw [hmix_profit]
    have hge : -(∑ k ∈ Finset.range (N + 1), wt k) ≤
        ∑ k ∈ Finset.range (N + 1),
          worldProfit P eval (occamSingleTrader P φ wt c k (max k start)) w N := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ =>
        occamSingle_profit_ge P eval φ wt hc k (max k start) w (hnn N w hw k) (hwt_nn k) N
    linarith [hkraft N]
  -- Prove by contradiction!
  by_contra hnot
  push Not at hnot
  have hlo : BoundedBelowStream W eval P (universalOccamTrader P φ wt) := by
    refine ⟨1, fun N w hw => ?_⟩
    rw [huniv_profit w N]
    have h1 : -(∑ m ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (m + 1)) ≤
        ∑ m ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (m + 1) *
          worldProfit P eval (occamMixTrader P φ wt (((1 / 2 : R)) ^ (2 * m + 2)) m) w N := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      have hpos : (0 : R) ≤ ((1 / 2 : R)) ^ (m + 1) := pow_nonneg (by norm_num) _
      have hc : (0 : R) < ((1 / 2 : R)) ^ (2 * m + 2) := pow_pos (by norm_num) _
      have hge := mul_le_mul_of_nonneg_left (hmix_ge _ hc m N w hw) hpos
      linarith
    rw [Construction.sum_half_pow_succ N] at h1
    have hpow : (0 : R) ≤ ((1 / 2 : R)) ^ (N + 1) := pow_nonneg (by norm_num) _
    linarith
  have hhi : ∀ M : R, ∃ N : ℕ, ∃ w ∈ W.atDay N,
      M < worldProfit P eval (universalOccamTrader P φ wt) w N := by
    intro M
    -- Choose scale `m` with `M + 1 < 2 ^ (m + 1)`
    obtain ⟨m, hm⟩ := Archimedean.arch (max M 0 + 1) (zero_lt_one : (0 : R) < 1)
    have h2pow : ((m : ℕ) : R) < (2 : R) ^ (m + 1) := by
      have hnat : m < 2 ^ (m + 1) := by
        calc m < 2 ^ m := Nat.lt_two_pow_self
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
      exact_mod_cast hnat
    let c : R := ((1 / 2 : R)) ^ (2 * m + 2)
    have hc : 0 < c := pow_pos (by norm_num) _
    obtain ⟨k, ⟨w₀, hw₀, hw₀1⟩, hinf⟩ := hnot c hc
    obtain ⟨N, hN_ge, hpN⟩ := hinf (max k m)
    have hmN : m ≤ N := le_trans (le_max_right k m) hN_ge
    have hkN : k ≤ N := le_trans (le_max_left k m) hN_ge
    refine ⟨N, w₀, W.limit_subset N hw₀, ?_⟩
    rw [huniv_profit w₀ N]
    -- Scale `m` earns `≥ 1 / c - 1 = 2 ^ (2 * m + 2) - 1`, weighted by `(1 / 2) ^ (m + 1)`
    have hscale_m :
        1 / c - 1 ≤ worldProfit P eval (occamMixTrader P φ wt c m) w₀ N := by
      rw [hmix_profit]
      have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hk_gain :=
        occamSingle_profit_triggered P eval φ wt hc k (max k m) w₀ hw₀1 hN_ge le_rfl hpN
      have hrest : -(∑ j ∈ (Finset.range (N + 1)).erase k, wt j) ≤
          ∑ j ∈ (Finset.range (N + 1)).erase k,
            worldProfit P eval (occamSingleTrader P φ wt c j (max j m)) w₀ N := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ =>
          occamSingle_profit_ge P eval φ wt hc j (max j m) w₀
            (hnn N w₀ (W.limit_subset N hw₀) j) (hwt_nn j) N
      have hsum_k : wt k + ∑ j ∈ (Finset.range (N + 1)).erase k, wt j =
          ∑ j ∈ Finset.range (N + 1), wt j := Finset.add_sum_erase _ _ hk_mem
      linarith [hkraft N]
    have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmN)
    rw [← Finset.add_sum_erase _ _ hm_mem]
    have hother : -(∑ j ∈ (Finset.range (N + 1)).erase m, ((1 / 2 : R)) ^ (j + 1)) ≤
        ∑ j ∈ (Finset.range (N + 1)).erase m,
          ((1 / 2 : R)) ^ (j + 1) *
            worldProfit P eval (occamMixTrader P φ wt (((1 / 2 : R)) ^ (2 * j + 2)) j) w₀ N := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hpos : (0 : R) ≤ ((1 / 2 : R)) ^ (j + 1) := pow_nonneg (by norm_num) _
      have hcj : (0 : R) < ((1 / 2 : R)) ^ (2 * j + 2) := pow_pos (by norm_num) _
      have hge := mul_le_mul_of_nonneg_left (hmix_ge _ hcj j N w₀ (W.limit_subset N hw₀)) hpos
      linarith
    have hprod_id : ((1 / 2 : R)) ^ (m + 1) * (1 / c) = (2 : R) ^ (m + 1) := by
      rw [mul_one_div, div_eq_iff (ne_of_gt hc)]
      dsimp [c]
      have h2m : 2 * m + 2 = (m + 1) + (m + 1) := by omega
      symm
      rw [h2m, pow_add ((1 / 2 : R)) (m + 1) (m + 1), ← mul_assoc, ← mul_pow]
      norm_num
    have hm_term : (2 : R) ^ (m + 1) - ((1 / 2 : R)) ^ (m + 1) ≤
        ((1 / 2 : R)) ^ (m + 1) *
          worldProfit P eval (occamMixTrader P φ wt c m) w₀ N := by
      have hpos : (0 : R) ≤ ((1 / 2 : R)) ^ (m + 1) := pow_nonneg (by norm_num) _
      have h1 := mul_le_mul_of_nonneg_left hscale_m hpos
      rw [mul_sub, mul_one, hprod_id] at h1
      exact h1
    have hsum_m : ((1 / 2 : R)) ^ (m + 1) +
        ∑ j ∈ (Finset.range (N + 1)).erase m, ((1 / 2 : R)) ^ (j + 1) =
        ∑ j ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (j + 1) :=
      Finset.add_sum_erase (Finset.range (N + 1)) (fun j => ((1 / 2 : R)) ^ (j + 1)) hm_mem
    have hsum_le1 : ∑ j ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (j + 1) ≤ 1 := by
      rw [Construction.sum_half_pow_succ N]
      have : (0 : R) ≤ ((1 / 2 : R)) ^ (N + 1) := pow_nonneg (by norm_num) _
      linarith
    have hm' : max M 0 + 1 ≤ (m : R) := by simpa [nsmul_eq_mul] using hm
    have hM_le : M ≤ max M 0 := le_max_left M 0
    linarith
  exact hLI _ hmem ⟨hlo, hhi⟩

end ParametricOccam

/-! ### §4.11–§4.12 Expectations of Probabilities (`thm:epr`) & Weighted Self-Trust (`thm:st`) -/

section ExpectationsAndSelfTrust

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! #### §4.11 Expectations of Probabilities (`thm:epr`) -/

/-- Next ready day for the sequential wait-until-verified `eprSellTrader`. -/
def eprReady (P : Market Φ R) (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ) (ε : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if eprReady P X selfPrice reveal ε n ≤ n ∧ ε ≤ P n (selfPrice n) - P n (X n) then
      max (n + 1) (reveal n + 1)
    else
      eprReady P X selfPrice reveal ε n

/-- Whether `eprSellTrader` sells `-1` share of `selfPrice n` on day `n`. -/
def eprSellCond (P : Market Φ R) (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ) (ε : R) (n : ℕ) : Prop :=
  eprReady P X selfPrice reveal ε n ≤ n ∧ ε ≤ P n (selfPrice n) - P n (X n)

instance (P : Market Φ R) (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ) (ε : R) :
    DecidablePred (eprSellCond P X selfPrice reveal ε) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Sequential wait-until-verified seller for Expectations of Probabilities (`thm:epr`). -/
noncomputable def eprSellTrader (P : Market Φ R) (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ) (ε : R) :
    Trader Φ R :=
  fun n => if eprSellCond P X selfPrice reveal ε n then Finsupp.single (selfPrice n) (-1) else 0

omit [IsStrictOrderedRing R] in
theorem eprReady_mono (P : Market Φ R) (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ) (ε : R) :
    Monotone (eprReady P X selfPrice reveal ε) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih ?_
    change eprReady P X selfPrice reveal ε k ≤
      if eprReady P X selfPrice reveal ε k ≤ k ∧ ε ≤ P k (selfPrice k) - P k (X k) then
        max (k + 1) (reveal k + 1)
      else eprReady P X selfPrice reveal ε k
    split_ifs with h
    · exact le_trans h.1 (le_trans (Nat.le_succ k) (le_max_left _ _))
    · exact le_rfl

omit [IsStrictOrderedRing R] in
theorem eprSellCond_sep (P : Market Φ R) (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ) (ε : R)
    {n₁ n₂ : ℕ} (h1 : eprSellCond P X selfPrice reveal ε n₁)
    (h2 : eprSellCond P X selfPrice reveal ε n₂) (hlt : n₁ < n₂) :
    reveal n₁ < n₂ := by
  have hnext : max (n₁ + 1) (reveal n₁ + 1) = eprReady P X selfPrice reveal ε (n₁ + 1) := by
    simp [eprReady, h1.1, h1.2]
  have hmono := eprReady_mono P X selfPrice reveal ε (Nat.succ_le_of_lt hlt)
  have hle : reveal n₁ + 1 ≤ n₂ :=
    le_trans (le_max_right (n₁ + 1) (reveal n₁ + 1)) (hnext ▸ le_trans hmono h2.1)
  omega

omit [IsStrictOrderedRing R] in
theorem eprSellCond_inf (P : Market Φ R) (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ) (ε : R)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, ε ≤ P n (selfPrice n) - P n (X n)) :
    ∀ N : ℕ, ∃ n ≥ N, eprSellCond P X selfPrice reveal ε n := by
  intro N
  let B := max N (eprReady P X selfPrice reveal ε N)
  obtain ⟨m, hm, hpm⟩ := hinf B
  have hex : ∃ d : ℕ, ε ≤ P (B + d) (selfPrice (B + d)) - P (B + d) (X (B + d)) :=
    ⟨m - B, by rwa [Nat.add_sub_of_le hm]⟩
  classical
  let d := Nat.find hex
  have hd_spec : ε ≤ P (B + d) (selfPrice (B + d)) - P (B + d) (X (B + d)) := Nat.find_spec hex
  by_cases hprev : ∃ k, N ≤ k ∧ k < B + d ∧ eprSellCond P X selfPrice reveal ε k
  · rcases hprev with ⟨k, hNk, _, hbk⟩
    exact ⟨k, hNk, hbk⟩
  · push Not at hprev
    have hconst : ∀ j ≤ B + d - N,
        eprReady P X selfPrice reveal ε (N + j) = eprReady P X selfPrice reveal ε N := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hprev_eq := ih (Nat.le_of_succ_le hj)
        have hnb : ¬ eprSellCond P X selfPrice reveal ε (N + j) :=
          hprev (N + j) (by omega) (by omega)
        have hnb' : ¬ (eprReady P X selfPrice reveal ε (N + j) ≤ N + j ∧
            ε ≤ P (N + j) (selfPrice (N + j)) - P (N + j) (X (N + j))) := hnb
        change (if eprReady P X selfPrice reveal ε (N + j) ≤ N + j ∧
            ε ≤ P (N + j) (selfPrice (N + j)) - P (N + j) (X (N + j)) then
            max (N + j + 1) (reveal (N + j) + 1)
          else eprReady P X selfPrice reveal ε (N + j)) = eprReady P X selfPrice reveal ε N
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnb'), hprev_eq]
    have hready : eprReady P X selfPrice reveal ε (B + d) = eprReady P X selfPrice reveal ε N := by
      have h := hconst (B + d - N) le_rfl
      have heq : N + (B + d - N) = B + d := by omega
      rwa [heq] at h
    refine ⟨B + d, by omega, ?_, hd_spec⟩
    rw [hready]
    exact le_trans (le_max_right N _) (Nat.le_add_right B d)

/-- **Expectations of Probabilities (`thm:epr`, Upper Half)**:
If `selfPrice n` is a `[0, 1]`-valued claim settling to `P n (X n)` by day `reveal n`, then
for every `ε > 0`, eventually `P n (selfPrice n) - P n (X n) < ε`. -/
theorem expectations_of_probabilities_upper [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ)
    (hbounds : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (selfPrice k) ∧ eval w (selfPrice k) ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (selfPrice k) = P k (X k))
    {ε : R} (hε : 0 < ε)
    (hmem : eprSellTrader P X selfPrice reveal ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (selfPrice n) - P n (X n) < ε := by
  by_contra hnot
  push Not at hnot
  let T := eprSellTrader P X selfPrice reveal ε
  have hinf := eprSellCond_inf P X selfPrice reveal ε hnot
  have hwp_eq : ∀ w N, worldProfit P eval T w N =
      ∑ k ∈ (Finset.range (N + 1)).filter (eprSellCond P X selfPrice reveal ε),
        (P k (selfPrice k) - eval w (selfPrice k)) := by
    intro w N
    unfold worldProfit
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold dayProfit T eprSellTrader
    split_ifs
    · rw [portfolioProfit_single]; ring
    · simp
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨1, fun N w hw => ?_⟩
    rw [hwp_eq]
    let S := (Finset.range (N + 1)).filter (eprSellCond P X selfPrice reveal ε)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
      have hm_cond : eprSellCond P X selfPrice reveal ε m := (Finset.mem_filter.mp hm_mem).2
      rw [← Finset.add_sum_erase S _ hm_mem]
      have hprev : 0 ≤ ∑ k ∈ S.erase m, (P k (selfPrice k) - eval w (selfPrice k)) := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
        have hlt : k < m := lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
        have hk_cond : eprSellCond P X selfPrice reveal ε k := (Finset.mem_filter.mp hk_mem).2
        have hrev : reveal k ≤ N :=
          le_trans (eprSellCond_sep P X selfPrice reveal ε hk_cond hm_cond hlt).le hm_le
        rw [hsettle k w (W.anti hrev hw)]
        linarith [hk_cond.2]
      have hlast : -1 ≤ P m (selfPrice m) - eval w (selfPrice m) := by
        linarith [(hP m (selfPrice m)).1, (hbounds m w (W.anti hm_le hw)).2]
      linarith
    · change -1 ≤ ∑ k ∈ S, (P k (selfPrice k) - eval w (selfPrice k))
      rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨t, ht⟩ := Archimedean.arch (M + 1) hε
    obtain ⟨N₀, hN₀⟩ :=
      exists_card_filter_range_ge (eprSellCond P X selfPrice reveal ε) hinf (t + 2)
    refine ⟨N₀, ?_⟩
    rw [hwp_eq]
    let S := (Finset.range (N₀ + 1)).filter (eprSellCond P X selfPrice reveal ε)
    have hScard : t + 2 ≤ S.card := hN₀
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    rw [← Finset.add_sum_erase S _ hm_mem]
    have hprev : (((S.erase m).card : ℕ) : R) * ε ≤
        ∑ k ∈ S.erase m, (P k (selfPrice k) - eval w₀ (selfPrice k)) := by
      calc (((S.erase m).card : ℕ) : R) * ε = ∑ _k ∈ S.erase m, ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_cond : eprSellCond P X selfPrice reveal ε k :=
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
          rw [hsettle k w₀ (W.limit_subset (reveal k) hw₀)]
          exact hk_cond.2
    have hlast : -1 ≤ P m (selfPrice m) - eval w₀ (selfPrice m) := by
      linarith [(hP m (selfPrice m)).1, (hbounds m w₀ (W.limit_subset m hw₀)).2]
    have hcard : t + 1 ≤ (S.erase m).card := by rw [Finset.card_erase_of_mem hm_mem]; omega
    have ht' : M + 1 ≤ (t : R) * ε := by simpa [nsmul_eq_mul] using ht
    have h1 : M + 1 < ((t + 1 : ℕ) : R) * ε := by push_cast; linarith
    have h2 : ((t + 1 : ℕ) : R) * ε ≤ (((S.erase m).card : ℕ) : R) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hε.le
    linarith
  exact hLI T hmem (exploitsStream_of_limit_unbounded hlo hhi)

/-- **Expectations of Probabilities (`thm:epr`, Lower Half)**:
Dual of `expectations_of_probabilities_upper`: eventually `P n (X n) - P n (selfPrice n) < ε`. -/
theorem expectations_of_probabilities_lower [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (X selfPrice : ℕ → Φ) (reveal : ℕ → ℕ)
    (hbounds : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (selfPrice k) ∧ eval w (selfPrice k) ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (selfPrice k) = P k (X k))
    {ε : R} (hε : 0 < ε)
    (hmem : (fun n => -(eprSellTrader (fun m χ => 1 - P m χ) X selfPrice reveal ε n)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (X n) - P n (selfPrice n) < ε := by
  let Pneg : Market Φ R := fun m χ => 1 - P m χ
  let evalNeg : World → Φ → R := fun w χ => 1 - eval w χ
  let Tneg := eprSellTrader Pneg X selfPrice reveal ε
  have hprof : ∀ w N, worldProfit P eval (fun n => -(Tneg n)) w N =
      worldProfit Pneg evalNeg Tneg w N := by
    intro w N
    unfold worldProfit
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold dayProfit
    rw [portfolioProfit_neg]
    unfold portfolioProfit Finsupp.sum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun χ _ => by dsimp [Pneg, evalNeg]; ring
  have hLI_neg : IsLogicalInductorStream W evalNeg {Tneg} Pneg := by
    intro T hT ⟨⟨B, hB⟩, hhi⟩
    rw [Set.mem_singleton_iff] at hT
    subst hT
    apply hLI (fun n => -(Tneg n)) hmem
    refine ⟨⟨B, fun N w hw => by rw [hprof]; exact hB N w hw⟩, fun M => ?_⟩
    obtain ⟨N, w, hw, hgt⟩ := hhi M
    exact ⟨N, w, hw, by rwa [hprof]⟩
  obtain ⟨N, hN⟩ := expectations_of_probabilities_upper hW hLI_neg X selfPrice reveal
    (fun k w hw => by
      dsimp [evalNeg]; constructor <;> linarith [(hbounds k w hw).1, (hbounds k w hw).2])
    (fun n χ => by dsimp [Pneg]; constructor <;> linarith [(hP n χ).1, (hP n χ).2])
    (fun k w hw => by dsimp [evalNeg, Pneg]; rw [hsettle k w hw])
    hε (Set.mem_singleton Tneg)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  dsimp [Pneg] at h
  linarith

/-! #### §4.12 Weighted Conditional Self-Trust (`thm:st`) -/

/-- Next ready day for the 3-leg weighted conditional self-trust arbitrage trader (`thm:st`). -/
def condTrustReady (P : Market Φ R) (Xw Wclaim : ℕ → Φ) (f reveal : ℕ → ℕ)
    (p ε : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if condTrustReady P Xw Wclaim f reveal p ε n ≤ n ∧
        ε ≤ p * P n (Wclaim n) - P n (Xw n) then
      max (f n + 1) (reveal n + 1)
    else
      condTrustReady P Xw Wclaim f reveal p ε n

/-- Whether `condTrustTrader` opens a 3-leg conditional self-trust position on day `n`. -/
def condTrustOpen (P : Market Φ R) (Xw Wclaim : ℕ → Φ) (f reveal : ℕ → ℕ)
    (p ε : R) (n : ℕ) : Prop :=
  condTrustReady P Xw Wclaim f reveal p ε n ≤ n ∧ ε ≤ p * P n (Wclaim n) - P n (Xw n)

instance (P : Market Φ R) (Xw Wclaim : ℕ → Φ) (f reveal : ℕ → ℕ) (p ε : R) :
    DecidablePred (condTrustOpen P Xw Wclaim f reveal p ε) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- 3-leg sequential arbitrage trader for **Weighted Conditional Self-Trust (`thm:st`)**:
* On open day `n`: buys `+1` share of `Xw n` (settling to `eval w (X n) * w_n`) and sells
  `-p` shares of `Wclaim n` (settling to `w_n`).
* On deferred day `f k` (for any earlier open `k < f k`): sells `-w_k` shares of `X k`, where
  `w_k = ctsIndGt δ (P (f k) (X k)) p` (causal on day `f k`!).
After `max (f k) (reveal k)`, `eval w (X k) * w_k` cancels identically, leaving
`w_k * (P (f k) (X k) - p) + (p * P k (Wclaim k) - P k (Xw k)) ≥ ε`! -/
noncomputable def condTrustTrader (P : Market Φ R) (X Xw Wclaim : ℕ → Φ)
    (f reveal : ℕ → ℕ) (p δ ε : R) : Trader Φ R :=
  fun n =>
    (if condTrustOpen P Xw Wclaim f reveal p ε n then
      Finsupp.single (Xw n) 1 + Finsupp.single (Wclaim n) (-p)
    else 0) +
    ∑ k ∈ (Finset.range n).filter (fun k => condTrustOpen P Xw Wclaim f reveal p ε k ∧ f k = n),
      Finsupp.single (X k) (-ctsIndGt δ (P n (X k)) p)

omit [IsStrictOrderedRing R] in
theorem condTrustReady_mono (P : Market Φ R) (Xw Wclaim : ℕ → Φ) (f reveal : ℕ → ℕ)
    (hf : ∀ n, n < f n) (p ε : R) :
    Monotone (condTrustReady P Xw Wclaim f reveal p ε) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih ?_
    change condTrustReady P Xw Wclaim f reveal p ε k ≤
      if condTrustReady P Xw Wclaim f reveal p ε k ≤ k ∧
          ε ≤ p * P k (Wclaim k) - P k (Xw k) then
        max (f k + 1) (reveal k + 1)
      else condTrustReady P Xw Wclaim f reveal p ε k
    split_ifs with h
    · have := hf k
      exact le_trans h.1 (le_trans (by omega : k ≤ f k + 1) (le_max_left _ _))
    · exact le_rfl

omit [IsStrictOrderedRing R] in
theorem condTrustOpen_sep (P : Market Φ R) (Xw Wclaim : ℕ → Φ) (f reveal : ℕ → ℕ)
    (hf : ∀ n, n < f n) (p ε : R) {n₁ n₂ : ℕ}
    (h1 : condTrustOpen P Xw Wclaim f reveal p ε n₁)
    (h2 : condTrustOpen P Xw Wclaim f reveal p ε n₂) (hlt : n₁ < n₂) :
    f n₁ < n₂ ∧ reveal n₁ < n₂ := by
  have hnext : max (f n₁ + 1) (reveal n₁ + 1) =
      condTrustReady P Xw Wclaim f reveal p ε (n₁ + 1) := by
    simp [condTrustReady, h1.1, h1.2]
  have hmono := condTrustReady_mono P Xw Wclaim f reveal hf p ε (Nat.succ_le_of_lt hlt)
  have hle1 : f n₁ + 1 ≤ n₂ :=
    le_trans (le_max_left _ _) (hnext ▸ le_trans hmono h2.1)
  have hle2 : reveal n₁ + 1 ≤ n₂ :=
    le_trans (le_max_right _ _) (hnext ▸ le_trans hmono h2.1)
  exact ⟨by omega, by omega⟩

omit [IsStrictOrderedRing R] in
theorem condTrustOpen_inf (P : Market Φ R) (Xw Wclaim : ℕ → Φ) (f reveal : ℕ → ℕ) (p ε : R)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, ε ≤ p * P n (Wclaim n) - P n (Xw n)) :
    ∀ N : ℕ, ∃ n ≥ N, condTrustOpen P Xw Wclaim f reveal p ε n := by
  intro N
  let B := max N (condTrustReady P Xw Wclaim f reveal p ε N)
  obtain ⟨m, hm, hpm⟩ := hinf B
  have hex : ∃ d : ℕ, ε ≤ p * P (B + d) (Wclaim (B + d)) - P (B + d) (Xw (B + d)) :=
    ⟨m - B, by rwa [Nat.add_sub_of_le hm]⟩
  classical
  let d := Nat.find hex
  have hd_spec : ε ≤ p * P (B + d) (Wclaim (B + d)) - P (B + d) (Xw (B + d)) := Nat.find_spec hex
  by_cases hprev : ∃ k, N ≤ k ∧ k < B + d ∧ condTrustOpen P Xw Wclaim f reveal p ε k
  · rcases hprev with ⟨k, hNk, _, hbk⟩
    exact ⟨k, hNk, hbk⟩
  · push Not at hprev
    have hconst : ∀ j ≤ B + d - N,
        condTrustReady P Xw Wclaim f reveal p ε (N + j) =
          condTrustReady P Xw Wclaim f reveal p ε N := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hprev_eq := ih (Nat.le_of_succ_le hj)
        have hnb : ¬ condTrustOpen P Xw Wclaim f reveal p ε (N + j) :=
          hprev (N + j) (by omega) (by omega)
        have hnb' : ¬ (condTrustReady P Xw Wclaim f reveal p ε (N + j) ≤ N + j ∧
            ε ≤ p * P (N + j) (Wclaim (N + j)) - P (N + j) (Xw (N + j))) := hnb
        change (if condTrustReady P Xw Wclaim f reveal p ε (N + j) ≤ N + j ∧
            ε ≤ p * P (N + j) (Wclaim (N + j)) - P (N + j) (Xw (N + j)) then
            max (f (N + j) + 1) (reveal (N + j) + 1)
          else condTrustReady P Xw Wclaim f reveal p ε (N + j)) =
          condTrustReady P Xw Wclaim f reveal p ε N
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnb'), hprev_eq]
    have hready : condTrustReady P Xw Wclaim f reveal p ε (B + d) =
        condTrustReady P Xw Wclaim f reveal p ε N := by
      have h := hconst (B + d - N) le_rfl
      have heq : N + (B + d - N) = B + d := by omega
      rwa [heq] at h
    refine ⟨B + d, by omega, ?_, hd_spec⟩
    rw [hready]
    exact le_trans (le_max_right N _) (Nat.le_add_right B d)

omit [IsStrictOrderedRing R] in
theorem worldProfit_condTrustTrader (P : Market Φ R) (eval : World → Φ → R)
    (X Xw Wclaim : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n) (p δ ε : R) (w : World)
    (N : ℕ) :
    worldProfit P eval (condTrustTrader P X Xw Wclaim f reveal p δ ε) w N =
      ∑ k ∈ (Finset.range (N + 1)).filter (condTrustOpen P Xw Wclaim f reveal p ε),
        ((eval w (Xw k) - P k (Xw k)) + p * (P k (Wclaim k) - eval w (Wclaim k)) +
          if f k ≤ N then ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - eval w (X k))
          else 0) := by
  have hdp_sum : ∀ (n : ℕ) (s : Finset ℕ) (g : ℕ → Portfolio Φ R),
      portfolioProfit P eval (∑ i ∈ s, g i) w n = ∑ i ∈ s, portfolioProfit P eval (g i) w n := by
    intro n s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]
  unfold worldProfit
  have hsplit_day : ∀ n ∈ Finset.range (N + 1),
      dayProfit P eval (condTrustTrader P X Xw Wclaim f reveal p δ ε) w n =
      (if condTrustOpen P Xw Wclaim f reveal p ε n then
        (eval w (Xw n) - P n (Xw n)) + p * (P n (Wclaim n) - eval w (Wclaim n))
      else 0) +
      ∑ k ∈ (Finset.range n).filter (fun k => condTrustOpen P Xw Wclaim f reveal p ε k ∧ f k = n),
        ctsIndGt δ (P n (X k)) p * (P n (X k) - eval w (X k)) := by
    intro n _
    unfold dayProfit condTrustTrader
    rw [portfolioProfit_add, hdp_sum]
    congr 1
    · split_ifs
      · rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]; ring
      · simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [portfolioProfit_single]; ring
  rw [Finset.sum_congr rfl hsplit_day, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hclose_eq :
      ∑ n ∈ Finset.range (N + 1),
        ∑ k ∈ (Finset.range n).filter (fun k => condTrustOpen P Xw Wclaim f reveal p ε k ∧ f k = n),
          ctsIndGt δ (P n (X k)) p * (P n (X k) - eval w (X k)) =
      ∑ k ∈ (Finset.range (N + 1)).filter (condTrustOpen P Xw Wclaim f reveal p ε),
        (if f k ≤ N then ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - eval w (X k)) else 0) := by
    have hinner : ∀ n ∈ Finset.range (N + 1),
        ∑ k ∈ (Finset.range n).filter (fun k => condTrustOpen P Xw Wclaim f reveal p ε k ∧ f k = n),
          ctsIndGt δ (P n (X k)) p * (P n (X k) - eval w (X k)) =
        ∑ k ∈ (Finset.range (N + 1)).filter (condTrustOpen P Xw Wclaim f reveal p ε),
          (if f k = n then ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - eval w (X k))
          else 0) := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [← Finset.sum_filter]
      have hset :
          (Finset.range n).filter (fun k => condTrustOpen P Xw Wclaim f reveal p ε k ∧ f k = n) =
          ((Finset.range (N + 1)).filter (condTrustOpen P Xw Wclaim f reveal p ε)).filter
            (fun k => f k = n) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hkn, ho, hfk⟩; exact ⟨⟨by omega, ho⟩, hfk⟩
        · rintro ⟨⟨_, ho⟩, hfk⟩; have := hf k; exact ⟨by omega, ho, hfk⟩
      rw [hset]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hfk : f k ≤ N
    · have hmem : f k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hfk)
      rw [Finset.sum_ite_eq]; simp [hmem, hfk]
    · have hnotmem : f k ∉ Finset.range (N + 1) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_ite_eq]; simp [hnotmem, hfk]
  rw [hclose_eq, ← Finset.sum_add_distrib]

/-- **Weighted Conditional Self-Trust (`thm:st`, `arXiv:1609.03543`)**:
For any deferral function `f` (`n < f n`), threshold `p ∈ [0, 1]`, ramp width `δ > 0`, and
`[0, 1]`-valued claims `X n`, `Xw n` (settling to `eval w (X n) * w_n`), and `Wclaim n`
(settling to `w_n := ctsIndGt δ (P (f n) (X n)) p`), for every `ε > 0`, eventually:
`p * P n (Wclaim n) - ε < P n (Xw n)`!
(Intuitively: conditional on future self assigning price `> p` to `X n`, current self's
conditional expectation `P n (Xw n) / P n (Wclaim n)` is at least `p`!) -/
theorem self_trust [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (X Xw Wclaim : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n)
    {p δ ε : R} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hX : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (X k) ∧ eval w (X k) ≤ 1)
    (hXw : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (Xw k) ∧ eval w (Xw k) ≤ 1)
    (hWc : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (Wclaim k) ∧ eval w (Wclaim k) ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle_Xw : ∀ k, ∀ w ∈ W.atDay (reveal k),
      eval w (Xw k) = eval w (X k) * ctsIndGt δ (P (f k) (X k)) p)
    (hsettle_Wc : ∀ k, ∀ w ∈ W.atDay (reveal k),
      eval w (Wclaim k) = ctsIndGt δ (P (f k) (X k)) p)
    (hmem : condTrustTrader P X Xw Wclaim f reveal p δ ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, p * P n (Wclaim n) - ε < P n (Xw n) := by
  by_contra hnot
  push Not at hnot
  have hinf := condTrustOpen_inf P Xw Wclaim f reveal p ε
    (fun N => by obtain ⟨n, hn, hle⟩ := hnot N; exact ⟨n, hn, by linarith⟩)
  let T := condTrustTrader P X Xw Wclaim f reveal p δ ε
  -- Helper: the settled term `w_k * (P (f k) (X k) - p)` is ALWAYS `≥ 0`!
  have hwt_nonneg_term : ∀ k,
      0 ≤ ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - p) := by
    intro k
    have hnn := ctsIndGt_nonneg δ (P (f k) (X k)) p
    by_cases hpos : 0 < ctsIndGt δ (P (f k) (X k)) p
    · have hgt := lt_of_ctsIndGt_pos hδ hpos
      exact mul_nonneg hnn (by linarith)
    · have hz : ctsIndGt δ (P (f k) (X k)) p = 0 := le_antisymm (not_lt.mp hpos) hnn
      simp [hz]
  -- Helper: any single unsettled term is bounded below by `-3`
  have hunsettled_ge : ∀ m N w, m ≤ N → w ∈ W.atDay N →
      -3 ≤ (eval w (Xw m) - P m (Xw m)) + p * (P m (Wclaim m) - eval w (Wclaim m)) +
        if f m ≤ N then ctsIndGt δ (P (f m) (X m)) p * (P (f m) (X m) - eval w (X m)) else 0 := by
    intro m N w hmN hw
    have h1 : -1 ≤ eval w (Xw m) - P m (Xw m) := by
      linarith [(hXw m w (W.anti hmN hw)).1, (hP m (Xw m)).2]
    have h2 : -1 ≤ p * (P m (Wclaim m) - eval w (Wclaim m)) := by
      have hd : -1 ≤ P m (Wclaim m) - eval w (Wclaim m) := by
        linarith [(hP m (Wclaim m)).1, (hWc m w (W.anti hmN hw)).2]
      have := mul_le_mul_of_nonneg_left hd hp0
      linarith
    have h3 : -1 ≤ if f m ≤ N then
        ctsIndGt δ (P (f m) (X m)) p * (P (f m) (X m) - eval w (X m)) else 0 := by
      split_ifs
      · have hwt_nn := ctsIndGt_nonneg δ (P (f m) (X m)) p
        have hwt_le1 := ctsIndGt_le_one δ (P (f m) (X m)) p
        have hd : -1 ≤ P (f m) (X m) - eval w (X m) := by
          linarith [(hP (f m) (X m)).1, (hX m w (W.anti hmN hw)).2]
        have := mul_le_mul_of_nonneg_left hd hwt_nn
        linarith
      · linarith
    linarith
  -- Part 1: Downside bounded below by -3
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨3, fun N w hw => ?_⟩
    rw [worldProfit_condTrustTrader P eval X Xw Wclaim f reveal hf p δ ε w N]
    let S := (Finset.range (N + 1)).filter (condTrustOpen P Xw Wclaim f reveal p ε)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
      have hm_open : condTrustOpen P Xw Wclaim f reveal p ε m := (Finset.mem_filter.mp hm_mem).2
      rw [← Finset.add_sum_erase S _ hm_mem]
      have hprev : 0 ≤ ∑ k ∈ S.erase m,
          ((eval w (Xw k) - P k (Xw k)) + p * (P k (Wclaim k) - eval w (Wclaim k)) +
            if f k ≤ N then ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - eval w (X k))
            else 0) := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
        have hlt : k < m := lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
        have hk_open : condTrustOpen P Xw Wclaim f reveal p ε k := (Finset.mem_filter.mp hk_mem).2
        have ⟨hfk_lt, hrev_lt⟩ := condTrustOpen_sep P Xw Wclaim f reveal hf p ε hk_open hm_open hlt
        have hfk_le : f k ≤ N := by omega
        have hrev_le : reveal k ≤ N := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hfk_le h),
          hsettle_Xw k w (W.anti hrev_le hw), hsettle_Wc k w (W.anti hrev_le hw)]
        have hcancel :
            (eval w (X k) * ctsIndGt δ (P (f k) (X k)) p - P k (Xw k)) +
              p * (P k (Wclaim k) - ctsIndGt δ (P (f k) (X k)) p) +
              ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - eval w (X k)) =
            ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - p) +
              (p * P k (Wclaim k) - P k (Xw k)) := by ring
        rw [hcancel]
        linarith [hwt_nonneg_term k, hk_open.2]
      linarith [hunsettled_ge m N w hm_le hw]
    · change -3 ≤ ∑ k ∈ S, _
      rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith
  -- Part 2: Unbounded above in any limit world `w₀ ∈ W.limit`
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨t, ht⟩ := Archimedean.arch (M + 3) hε
    obtain ⟨N₀, hN₀⟩ :=
      exists_card_filter_range_ge (condTrustOpen P Xw Wclaim f reveal p ε) hinf (t + 2)
    refine ⟨N₀, ?_⟩
    rw [worldProfit_condTrustTrader P eval X Xw Wclaim f reveal hf p δ ε w₀ N₀]
    let S := (Finset.range (N₀ + 1)).filter (condTrustOpen P Xw Wclaim f reveal p ε)
    have hScard : t + 2 ≤ S.card := hN₀
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_le : m ≤ N₀ := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hm_open : condTrustOpen P Xw Wclaim f reveal p ε m := (Finset.mem_filter.mp hm_mem).2
    rw [← Finset.add_sum_erase S _ hm_mem]
    have hprev : (((S.erase m).card : ℕ) : R) * ε ≤
        ∑ k ∈ S.erase m,
          ((eval w₀ (Xw k) - P k (Xw k)) + p * (P k (Wclaim k) - eval w₀ (Wclaim k)) +
            if f k ≤ N₀ then ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - eval w₀ (X k))
            else 0) := by
      calc (((S.erase m).card : ℕ) : R) * ε = ∑ _k ∈ S.erase m, ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
          have hlt : k < m := lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
          have hk_open : condTrustOpen P Xw Wclaim f reveal p ε k := (Finset.mem_filter.mp hk_mem).2
          have ⟨hfk_lt, _⟩ := condTrustOpen_sep P Xw Wclaim f reveal hf p ε hk_open hm_open hlt
          have hfk_le : f k ≤ N₀ := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hfk_le h),
            hsettle_Xw k w₀ (W.limit_subset (reveal k) hw₀),
            hsettle_Wc k w₀ (W.limit_subset (reveal k) hw₀)]
          have hcancel :
              (eval w₀ (X k) * ctsIndGt δ (P (f k) (X k)) p - P k (Xw k)) +
                p * (P k (Wclaim k) - ctsIndGt δ (P (f k) (X k)) p) +
                ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - eval w₀ (X k)) =
              ctsIndGt δ (P (f k) (X k)) p * (P (f k) (X k) - p) +
                (p * P k (Wclaim k) - P k (Xw k)) := by ring
          rw [hcancel]
          linarith [hwt_nonneg_term k, hk_open.2]
    have hcard : t + 1 ≤ (S.erase m).card := by rw [Finset.card_erase_of_mem hm_mem]; omega
    have ht' : M + 3 ≤ (t : R) * ε := by simpa [nsmul_eq_mul] using ht
    have h1 : M + 3 < ((t + 1 : ℕ) : R) * ε := by push_cast; linarith
    have h2 : ((t + 1 : ℕ) : R) * ε ≤ (((S.erase m).card : ℕ) : R) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hε.le
    linarith [hunsettled_ge m N₀ w₀ hm_le (W.limit_subset N₀ hw₀)]
  exact hLI T hmem (exploitsStream_of_limit_unbounded hlo hhi)

end ExpectationsAndSelfTrust

end Rati.LogicalInduction
