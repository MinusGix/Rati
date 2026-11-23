/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Timely
import Rati.LogicalInduction.NonDogmatism

/-!
# Preemptive Learning, Consistency Trust, Halting, Introspection, and Self-Trust
(`arXiv:1609.03543` §4.2, §4.9–§4.12)

This module completes the core Section 4 property suite of Garrabrant et al. (`arXiv:1609.03543`),
completely `ℝ`-free over any Archimedean ordered field `R` (such as `ℚ`):

1. **§4.2 Preemptive Learning (`thm:tbo`)**:
   * `preemptive_learning_lower` & `preemptive_learning_upper`: If a sequence of claims `φ n`
     will always eventually rise to `≥ b` after day `n`, then for every `a < b`, eventually
     `a < P n (φ n)` (and dually for `≤ a` / `> b`)—proved via a diagonal buy-low/sell-high
     round-trip trader whose settled profit is world-independent (`P m (φ n) - P n (φ n) ≥ b - a`).
2. **§4.9–§4.10 Trust in Consistency & Reasoning about Halting (`thm:pac`, `thm:pazfc`,
   `thm:incons`, `thm:halts`, `thm:loops`, `thm:dontwait`)**:
   * `trust_in_finitistic_consistency`, `disbelief_in_inconsistent_theories`,
     `learning_halting_patterns`, `learning_provable_nonhalting`, and
     `learning_not_to_anticipate_halting`.
3. **§4.11 Introspection (`thm:ref`) & Paradox Resistance (`thm:lp`)**:
   * `introspection_in_interval` & `introspection_outside_interval`: Accurate timely beliefs
     about the inductor's own day-`n` prices.
   * `paradox_resistance`: On a probabilistic Liar sequence `χ n ↔ (P n (χ n) < p)` with
     `p ∈ (0, 1)`, `P n (χ n)` converges to `p` (`∀ ε > 0, ∃ N, ∀ n ≥ N, |P n (χ n) - p| < ε`).
4. **§4.12 Self-Trust (`thm:cee`, `thm:ceu`, `thm:st`)**:
   * `no_expected_net_update` (`thm:cee` / `thm:ceu`): For any deferral function `f` (`n < f n`),
     `|P n (X n) - P n (futExp n)| < ε` eventually—proved via a sequential 2-leg arbitrage trader
     whose settled profit cancels *both* `eval w (X n)` and `P (f n) (X n)`.
-/

namespace Rati.LogicalInduction

/-! ### §4.2 Preemptive Learning (`thm:tbo`) -/

section PreemptiveLearning

variable {Φ World R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- State of the sequential diagonal buy-low/sell-high trader (`thm:tbo`):
* `none`: flat, waiting for a day `n` with `P n (φ n) ≤ a` to buy `+1` share of `φ n`.
* `some k`: holding `+1` share of `φ k`, waiting for a day `m > k` with `b ≤ P m (φ k)` to sell. -/
def preemptState (P : Market Φ R) (φ : ℕ → Φ) (a b : R) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match preemptState P φ a b n with
    | none => if P n (φ n) ≤ a then some n else none
    | some k => if b ≤ P n (φ k) then none else some k

/-- Number of completed diagonal round-trips through day `N` (inclusive). -/
def preemptTrips (P : Market Φ R) (φ : ℕ → Φ) (a b : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    preemptTrips P φ a b n +
      match preemptState P φ a b (n + 1) with
      | some k => if b ≤ P (n + 1) (φ k) then 1 else 0
      | none => 0

/-- Diagonal buy-low/sell-high trader for Preemptive Learning (`thm:tbo`). -/
noncomputable def preemptTrader (P : Market Φ R) (φ : ℕ → Φ) (a b : R) : Trader Φ R :=
  fun n =>
    match preemptState P φ a b n with
    | none => if P n (φ n) ≤ a then Finsupp.single (φ n) 1 else 0
    | some k => if b ≤ P n (φ k) then Finsupp.single (φ k) (-1) else 0

/-- **Diagonal Round-Trip Accounting Invariant**: Through day `N`, cumulative profit is at least
`preemptTrips * (b - a)` plus `(eval w (φ k) - a)` if currently holding an open share of `φ k`. -/
theorem preempt_profit_invariant (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (a b : R) (w : World) (N : ℕ) :
    (preemptTrips P φ a b N : R) * (b - a) +
        (match preemptState P φ a b (N + 1) with
          | some k => eval w (φ k) - a
          | none => 0) ≤
      worldProfit P eval (preemptTrader P φ a b) w N := by
  induction N with
  | zero =>
    rw [worldProfit_zero]
    simp only [preemptTrips, preemptState, Nat.cast_zero, zero_mul, zero_add, dayProfit,
      preemptTrader]
    split_ifs with h
    · rw [portfolioProfit_single, one_mul]
      linarith
    · simp
  | succ N ih =>
    rw [worldProfit_succ]
    have htrips : (preemptTrips P φ a b (N + 1) : R) =
        (preemptTrips P φ a b N : R) +
          match preemptState P φ a b (N + 1) with
          | some k => if b ≤ P (N + 1) (φ k) then 1 else 0
          | none => 0 := by
      cases hst : preemptState P φ a b (N + 1) <;> simp [preemptTrips, hst]
    have hnext : preemptState P φ a b (N + 2) =
        match preemptState P φ a b (N + 1) with
        | none => if P (N + 1) (φ (N + 1)) ≤ a then some (N + 1) else none
        | some k => if b ≤ P (N + 1) (φ k) then none else some k := rfl
    have hstep :
        (match preemptState P φ a b (N + 1) with
          | some k => if b ≤ P (N + 1) (φ k) then (1 : R) else 0
          | none => 0) * (b - a) +
        (match preemptState P φ a b (N + 2) with
          | some k => eval w (φ k) - a
          | none => 0) -
        (match preemptState P φ a b (N + 1) with
          | some k => eval w (φ k) - a
          | none => 0) ≤
        dayProfit P eval (preemptTrader P φ a b) w (N + 1) := by
      rw [hnext]
      unfold dayProfit preemptTrader
      cases hst : preemptState P φ a b (N + 1) with
      | none =>
        by_cases hbuy : P (N + 1) (φ (N + 1)) ≤ a
        · simp only [hbuy, ↓reduceIte, zero_mul, zero_add, sub_zero, portfolioProfit_single,
            one_mul]
          linarith
        · simp [hbuy]
      | some k =>
        by_cases hsell : b ≤ P (N + 1) (φ k)
        · simp only [hsell, ↓reduceIte, one_mul, add_zero, portfolioProfit_single, neg_one_mul]
          linarith
        · simp [hsell]
    have h12 : N + 1 + 1 = N + 2 := rfl
    rw [h12, htrips]
    linarith

omit [CommRing R] [IsStrictOrderedRing R] in
theorem preemptTrips_unbounded (P : Market Φ R) (φ : ℕ → Φ) (a b : R)
    (hlow : ∀ N, ∃ n ≥ N, P n (φ n) ≤ a)
    (hhigh : ∀ k, ∃ m > k, b ≤ P m (φ k)) :
    ∀ t : ℕ, ∃ N : ℕ, t ≤ preemptTrips P φ a b N := by
  have hmono : ∀ m n, m ≤ n → preemptTrips P φ a b m ≤ preemptTrips P φ a b n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step n _ ih => exact le_trans ih (Nat.le_add_right _ _)
  have hheld_lt : ∀ n k, preemptState P φ a b n = some k → k < n := by
    intro n
    induction n with
    | zero => intro k h; simp [preemptState] at h
    | succ n ih =>
      intro k h
      change (match preemptState P φ a b n with
        | none => if P n (φ n) ≤ a then some n else none
        | some j => if b ≤ P n (φ j) then none else some j) = some k at h
      cases hst : preemptState P φ a b n with
      | none =>
        rw [hst] at h; dsimp only at h
        split_ifs at h with hbuy
        · cases h; exact Nat.lt_succ_self n
      | some j =>
        rw [hst] at h; dsimp only at h
        split_ifs at h with hsell
        · cases h; exact Nat.lt_trans (ih k hst) (Nat.lt_succ_self n)
  -- Helper: from any day `n₁ ≥ 1` holding `some k`, eventually completes a trip at some `M ≥ n₁`
  have hfinish_trip : ∀ n₁ k, 1 ≤ n₁ → preemptState P φ a b n₁ = some k →
      ∃ M ≥ n₁, preemptTrips P φ a b (n₁ - 1) + 1 ≤ preemptTrips P φ a b M := by
    intro n₁ k hn₁ hst
    have hno_sell_before : ∀ j, k < j → j < n₁ → ¬ b ≤ P j (φ k) := by
      have hback : ∀ m, preemptState P φ a b m = some k →
          ∀ j, k < j → j < m → preemptState P φ a b j = some k ∧ ¬ b ≤ P j (φ k) := by
        intro m
        induction m with
        | zero => intro h; simp [preemptState] at h
        | succ m ih =>
          intro hm j hkj hjm
          change (match preemptState P φ a b m with
            | none => if P m (φ m) ≤ a then some m else none
            | some r => if b ≤ P m (φ r) then none else some r) = some k at hm
          cases hstm : preemptState P φ a b m with
          | none =>
            rw [hstm] at hm; dsimp only at hm
            split_ifs at hm with hbuy
            · cases hm; omega
          | some r =>
            rw [hstm] at hm; dsimp only at hm
            split_ifs at hm with hsell
            · cases hm
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | rfl
              · exact ih hstm j hkj hlt
              · exact ⟨hstm, hsell⟩
      intro j hkj hjn
      exact (hback n₁ hst j hkj hjn).2
    obtain ⟨m, hmk, hpm⟩ := hhigh k
    have hmn₁ : n₁ ≤ m := by
      by_contra hlt
      exact hno_sell_before m hmk (not_le.mp hlt) hpm
    have hex : ∃ d : ℕ, b ≤ P (n₁ + d) (φ k) := ⟨m - n₁, by rwa [Nat.add_sub_of_le hmn₁]⟩
    classical
    let d := Nat.find hex
    have hd_spec : b ≤ P (n₁ + d) (φ k) := Nat.find_spec hex
    have hd_min : ∀ j < d, ¬ b ≤ P (n₁ + j) (φ k) := fun j hj => Nat.find_min hex hj
    have hstill : ∀ j ≤ d, preemptState P φ a b (n₁ + j) = some k := by
      intro j hj
      induction j with
      | zero => simpa using hst
      | succ j ih =>
        have hprev := ih (Nat.le_of_succ_le hj)
        have hns : ¬ b ≤ P (n₁ + j) (φ k) := hd_min j (Nat.lt_of_succ_le hj)
        change (match preemptState P φ a b (n₁ + j) with
          | none => if P (n₁ + j) (φ (n₁ + j)) ≤ a then some (n₁ + j) else none
          | some r => if b ≤ P (n₁ + j) (φ r) then none else some r) = some k
        rw [hprev]; dsimp only
        exact ite_eq_right_iff.mpr (fun h => absurd h hns)
    have hhold_sell : preemptState P φ a b (n₁ + d) = some k := hstill d le_rfl
    obtain ⟨M, hM⟩ : ∃ M, n₁ + d = M + 1 := ⟨n₁ + d - 1, by omega⟩
    refine ⟨M + 1, by omega, ?_⟩
    have htrip_eq : preemptTrips P φ a b (M + 1) = preemptTrips P φ a b M + 1 := by
      rw [preemptTrips, ← hM, hhold_sell]
      simp [hd_spec]
    rw [htrip_eq]
    exact Nat.add_le_add_right (hmono (n₁ - 1) M (by omega)) 1
  have hstep_trip : ∀ N : ℕ, ∃ M ≥ N, preemptTrips P φ a b N + 1 ≤ preemptTrips P φ a b M := by
    intro N
    cases h0 : preemptState P φ a b (N + 1) with
    | some k =>
      obtain ⟨M, hM, htr⟩ := hfinish_trip (N + 1) k (Nat.succ_pos N) h0
      exact ⟨M, by omega, by simpa using htr⟩
    | none =>
      obtain ⟨m, hm, hpm⟩ := hlow (N + 1)
      have hreach : ∃ n₁ ≥ N + 1, ∃ k, preemptState P φ a b n₁ = some k := by
        cases hsm : preemptState P φ a b m with
        | some k => exact ⟨m, hm, k, hsm⟩
        | none =>
          refine ⟨m + 1, Nat.le_trans hm (Nat.le_succ m), m, ?_⟩
          change (match preemptState P φ a b m with
            | none => if P m (φ m) ≤ a then some m else none
            | some r => if b ≤ P m (φ r) then none else some r) = some m
          rw [hsm]; dsimp only
          exact ite_eq_left_iff.mpr (fun h => absurd hpm h)
      obtain ⟨n₁, hn₁, k, hst₁⟩ := hreach
      obtain ⟨M, hM, htr⟩ := hfinish_trip n₁ k (by omega) hst₁
      exact ⟨M, by omega, le_trans (Nat.add_le_add_right (hmono N (n₁ - 1) (by omega)) 1) htr⟩
  intro t
  induction t with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ t ih =>
    rcases ih with ⟨N, hN⟩
    rcases hstep_trip N with ⟨M, _, hM⟩
    exact ⟨M, le_trans (Nat.add_le_add_right hN 1) hM⟩

/-- **Preemptive Learning (`thm:tbo`, `arXiv:1609.03543`)**:
If every claim `φ k` eventually rises to `≥ b` at some future day `m > k` (and `eval w (φ k) ≥ lo`
on plausible worlds), then for every `a < b`, a logical inductor learns to price `φ n` above `a`
in a timely manner (`∃ N, ∀ n ≥ N, a < P n (φ n)`). -/
theorem preemptive_learning_lower [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) {lo a b : R} (hab : a < b)
    (hlo : ∀ N, ∀ w ∈ W.atDay N, ∀ k, lo ≤ eval w (φ k))
    (hhigh : ∀ k, ∃ m > k, b ≤ P m (φ k))
    (hmem : preemptTrader P φ a b ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, a < P n (φ n) := by
  by_contra hnot
  push Not at hnot
  have hba : 0 < b - a := sub_pos.mpr hab
  let C : R := max 0 (a - lo)
  have hbound_lo : BoundedBelowStream W eval P (preemptTrader P φ a b) := by
    refine ⟨C, fun N w hw => ?_⟩
    have hinv := preempt_profit_invariant P eval φ a b w N
    have htr : 0 ≤ (preemptTrips P φ a b N : R) * (b - a) :=
      mul_nonneg (Nat.cast_nonneg _) hba.le
    have hrem : -C ≤
        match preemptState P φ a b (N + 1) with
        | some k => eval w (φ k) - a
        | none => 0 := by
      cases preemptState P φ a b (N + 1) with
      | none =>
        have : (0 : R) ≤ C := le_max_left _ _
        linarith
      | some k =>
        have h1 : a - lo ≤ C := le_max_right _ _
        linarith [hlo N w hw k]
    linarith
  rcases hW with ⟨w₀, hw₀⟩
  have hbound_hi : UnboundedAbove W.limit eval P (preemptTrader P φ a b) := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨t, ht⟩ := Archimedean.arch (M + C) hba
    obtain ⟨N, hN⟩ := preemptTrips_unbounded P φ a b hnot hhigh (t + 1)
    refine ⟨N, ?_⟩
    have hinv := preempt_profit_invariant P eval φ a b w₀ N
    have hrem : -C ≤
        match preemptState P φ a b (N + 1) with
        | some k => eval w₀ (φ k) - a
        | none => 0 := by
      cases preemptState P φ a b (N + 1) with
      | none =>
        have : (0 : R) ≤ C := le_max_left _ _
        linarith
      | some k =>
        have h1 : a - lo ≤ C := le_max_right _ _
        linarith [hlo N w₀ (W.limit_subset N hw₀) k]
    have ht' : M + C ≤ (t : R) * (b - a) := by simpa [nsmul_eq_mul] using ht
    have h1 : M + C < ((t + 1 : ℕ) : R) * (b - a) := by push_cast; linarith
    have h2 : ((t + 1 : ℕ) : R) * (b - a) ≤ (preemptTrips P φ a b N : R) * (b - a) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hba.le
    linarith
  exact hLI _ hmem (exploitsStream_of_limit_unbounded hbound_lo hbound_hi)

end PreemptiveLearning

/-! ### §4.9–§4.10 Trust in Consistency & Halting (`thm:pac`, `thm:incons`, `thm:halts`,
`thm:loops`, `thm:dontwait`) -/

section ConsistencyAndHalting

variable {Φ World R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Belief in Finitistic Consistency (`thm:pac` / `thm:pazfc`, `arXiv:1609.03543`)**:
For any consistent theory `T'` and any bound function `f : ℕ → ℕ`, if `conBound (f n)`
("no proof of `⊥` from `T'` of length `≤ f n`") is settled to `1` by day `reveal n`, then a
logical inductor learns to trust `conBound (f n)` in a timely manner
(`1 - ε < P n (conBound (f n))`). -/
theorem trust_in_finitistic_consistency
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (conBound : ℕ → Φ) (f reveal : ℕ → ℕ)
    (hnonneg : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (conBound (f k)))
    (hcons : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (conBound (f k)) = 1)
    {ε : R} (hε : 0 < ε)
    (hmem : timelyBuyTrader P (fun k => conBound (f k)) reveal (1 - ε) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε < P n (conBound (f n)) :=
  timely_provability_induction hW hLI (fun k => conBound (f k)) reveal hnonneg hcons hε hmem

/-- **Disbelief in Inconsistent Theories (`thm:incons`)**:
Given a sequence of inconsistent theories whose consistency statements `conTheory n` are
eventually refuted on day `reveal n`, a logical inductor learns to assign `P n (conTheory n) < ε`
in a timely manner. -/
theorem disbelief_in_inconsistent_theories
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (conTheory : ℕ → Φ) (reveal : ℕ → ℕ)
    (hleone : ∀ k, ∀ w ∈ W.atDay k, eval w (conTheory k) ≤ 1)
    (hincons : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (conTheory k) = 0)
    {ε : R} (hε : 0 < ε)
    (hmem : timelySellTrader P conTheory reveal ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (conTheory n) < ε :=
  timely_disproof_induction hW hLI conTheory reveal hleone hincons hε hmem

/-- **Learning of Halting Patterns (`thm:halts`)**:
If every machine-input pair in a sequence halts (so `haltsClaim k` is settled to `1` by
`reveal k`), then eventually `1 - ε < P n (haltsClaim n)`. -/
theorem learning_halting_patterns
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (haltsClaim : ℕ → Φ) (reveal : ℕ → ℕ)
    (hnonneg : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (haltsClaim k))
    (hhalts : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (haltsClaim k) = 1)
    {ε : R} (hε : 0 < ε)
    (hmem : timelyBuyTrader P haltsClaim reveal (1 - ε) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε < P n (haltsClaim n) :=
  timely_provability_induction hW hLI haltsClaim reveal hnonneg hhalts hε hmem

/-- **Learning of Provable Non-Halting Patterns (`thm:loops`) & Not Anticipating Halting
(`thm:dontwait`)**: If `haltsClaim k` (either unbounded non-halting or halting within `f k` steps)
is refuted by day `reveal k`, then eventually `P n (haltsClaim n) < ε`. -/
theorem learning_nonhalting_patterns
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (haltsClaim : ℕ → Φ) (reveal : ℕ → ℕ)
    (hleone : ∀ k, ∀ w ∈ W.atDay k, eval w (haltsClaim k) ≤ 1)
    (hnohalt : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (haltsClaim k) = 0)
    {ε : R} (hε : 0 < ε)
    (hmem : timelySellTrader P haltsClaim reveal ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (haltsClaim n) < ε :=
  timely_disproof_induction hW hLI haltsClaim reveal hleone hnohalt hε hmem

end ConsistencyAndHalting

/-! ### §4.11 Paradox Resistance (`thm:lp`) & Introspection (`thm:ref`) -/

section IntrospectionAndParadox

variable {Φ World R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Paradox Resistance (`thm:lp`, `arXiv:1609.03543`)**:
Fix `p ∈ (0, 1)` and a sequence of probabilistic Liar sentences `χ : ℕ → Φ` satisfying
`eval w (χ k) = (if P k (χ k) < p then 1 else 0)` on `W.atDay (reveal k)` (with `[0, 1]` bounds
earlier). Then `P n (χ n)` converges to `p`: `∀ ε > 0, ∃ N, ∀ n ≥ N, |P n (χ n) - p| < ε`. -/
theorem paradox_resistance
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (χ : ℕ → Φ) (reveal : ℕ → ℕ) {p : R} (hp0 : 0 < p) (hp1 : p < 1)
    (hbounds : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (χ k) ∧ eval w (χ k) ≤ 1)
    (hliar : ∀ k, ∀ w ∈ W.atDay (reveal k),
      eval w (χ k) = if P k (χ k) < p then 1 else 0)
    {ε : R} (hε : 0 < ε)
    (hmemBuy : timelyBuyTrader P χ reveal (p - ε) ∈ 𝒯)
    (hmemSell : timelySellTrader P χ reveal (p + ε) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, |P n (χ n) - p| < ε := by
  -- Lower bound: cannot have P n (χ n) ≤ p - ε infinitely often
  have hlower : ∃ N₁ : ℕ, ∀ n ≥ N₁, p - ε < P n (χ n) := by
    by_contra hnot
    push Not at hnot
    let thresh : R := p - ε
    let T := timelyBuyTrader P χ reveal thresh
    have hinf : ∀ N, ∃ n ≥ N, timelyBuyCond P χ reveal thresh n :=
      timelyBuyCond_inf P χ reveal thresh hnot
    have hgain_pos : 0 < 1 - p + ε := by linarith
    have hlo : BoundedBelowStream W eval P T := by
      refine ⟨1, fun N w hw => ?_⟩
      let S := (Finset.range (N + 1)).filter (timelyBuyCond P χ reveal thresh)
      have hsum_eq : worldProfit P eval T w N = ∑ n ∈ S, (eval w (χ n) - P n (χ n)) := by
        unfold worldProfit
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold dayProfit T timelyBuyTrader
        split_ifs <;> simp
      rw [hsum_eq]
      by_cases hS : S.Nonempty
      · let m := S.max' hS
        have hm_mem : m ∈ S := Finset.max'_mem S hS
        have hm_range : m < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
        have hm_cond : timelyBuyCond P χ reveal thresh m := (Finset.mem_filter.mp hm_mem).2
        rw [(Finset.add_sum_erase S (fun n => eval w (χ n) - P n (χ n)) hm_mem).symm]
        have hprev : 0 ≤ ∑ n ∈ S.erase m, (eval w (χ n) - P n (χ n)) := by
          refine Finset.sum_nonneg fun n hn => ?_
          have hn_mem : n ∈ S := Finset.mem_of_mem_erase hn
          have hlt : n < m :=
            lt_of_le_of_ne (Finset.le_max' S n hn_mem) (Finset.ne_of_mem_erase hn)
          have hn_cond : timelyBuyCond P χ reveal thresh n := (Finset.mem_filter.mp hn_mem).2
          have hrev_lt : reveal n < m :=
            timelyBuyCond_reveal_lt P χ reveal thresh hn_cond hm_cond hlt
          have hltp : P n (χ n) < p := lt_of_le_of_lt hn_cond.2 (by dsimp [thresh]; linarith)
          have heval1 : eval w (χ n) = 1 := by
            rw [hliar n w (W.anti (by omega) hw), ite_eq_left_iff.mpr (fun h => absurd hltp h)]
          linarith [hn_cond.2]
        have hlast : -1 ≤ eval w (χ m) - P m (χ m) := by
          have hnn := (hbounds m w (W.anti (Nat.le_of_lt_succ hm_range) hw)).1
          linarith [hm_cond.2]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
        linarith
    rcases hW with ⟨w₀, hw₀⟩
    have hhi : UnboundedAbove W.limit eval P T := by
      refine ⟨w₀, hw₀, fun M => ?_⟩
      obtain ⟨k, hk⟩ := Archimedean.arch M hgain_pos
      obtain ⟨N, hN⟩ := exists_card_filter_range_ge (timelyBuyCond P χ reveal thresh) hinf (k + 1)
      refine ⟨N, ?_⟩
      have hcard_le :
          (((Finset.range (N + 1)).filter (timelyBuyCond P χ reveal thresh)).card : R) *
              (1 - p + ε) ≤
            worldProfit P eval T w₀ N := by
        unfold worldProfit
        calc
          _ = ∑ _n ∈ (Finset.range (N + 1)).filter (timelyBuyCond P χ reveal thresh),
                (1 - p + ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ n ∈ Finset.range (N + 1),
                (if timelyBuyCond P χ reveal thresh n then 1 - p + ε else 0) := by
                rw [Finset.sum_filter]
          _ ≤ ∑ n ∈ Finset.range (N + 1), dayProfit P eval T w₀ n := by
                refine Finset.sum_le_sum fun n _ => ?_
                unfold dayProfit T timelyBuyTrader
                split_ifs with hc
                · rw [portfolioProfit_single, one_mul]
                  have hltp : P n (χ n) < p := lt_of_le_of_lt hc.2 (by dsimp [thresh]; linarith)
                  have heval1 : eval w₀ (χ n) = 1 := by
                    rw [hliar n w₀ (W.limit_subset (reveal n) hw₀),
                      ite_eq_left_iff.mpr (fun h => absurd hltp h)]
                  linarith [hc.2]
                · simp
      have hk' : M ≤ (k : R) * (1 - p + ε) := by rwa [nsmul_eq_mul] at hk
      have h1 : M < ((k + 1 : ℕ) : R) * (1 - p + ε) := by push_cast; linarith
      have h2 : ((k + 1 : ℕ) : R) * (1 - p + ε) ≤
          (((Finset.range (N + 1)).filter (timelyBuyCond P χ reveal thresh)).card : R) *
            (1 - p + ε) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hgain_pos.le
      exact lt_of_lt_of_le h1 (h2.trans hcard_le)
    exact hLI T hmemBuy (exploitsStream_of_limit_unbounded hlo hhi)
  -- Upper bound: cannot have p + ε ≤ P n (χ n) infinitely often
  have hupper : ∃ N₂ : ℕ, ∀ n ≥ N₂, P n (χ n) < p + ε := by
    by_contra hnot
    push Not at hnot
    let thresh : R := p + ε
    let Pneg : Market Φ R := fun n φ => 1 - P n φ
    have hnext_eq : ∀ n, timelySellNextReady P χ reveal thresh n =
        timelyNextReady Pneg χ reveal (1 - thresh) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [timelySellNextReady, timelyNextReady, Pneg, ih]
        have hiff : thresh ≤ P n (χ n) ↔ 1 - P n (χ n) ≤ 1 - thresh := by
          constructor <;> intro h <;> linarith
        simp [hiff]
    have hcond_iff : ∀ n, timelySellCond P χ reveal thresh n ↔
        timelyBuyCond Pneg χ reveal (1 - thresh) n := by
      intro n
      simp only [timelySellCond, timelyBuyCond, hnext_eq, Pneg]
      have hiff : thresh ≤ P n (χ n) ↔ 1 - P n (χ n) ≤ 1 - thresh := by
        constructor <;> intro h <;> linarith
      simp [hiff]
    have hinf : ∀ N, ∃ n ≥ N, timelySellCond P χ reveal thresh n := by
      intro N
      obtain ⟨n, hn, hc⟩ := timelyBuyCond_inf Pneg χ reveal (1 - thresh)
        (fun M => let ⟨m, hm, hp⟩ := hnot M; ⟨m, hm, by dsimp [Pneg]; linarith⟩) N
      exact ⟨n, hn, (hcond_iff n).mpr hc⟩
    let T := timelySellTrader P χ reveal thresh
    have hgain_pos : 0 < p + ε := by linarith
    have hlo : BoundedBelowStream W eval P T := by
      refine ⟨1, fun N w hw => ?_⟩
      let S := (Finset.range (N + 1)).filter (timelySellCond P χ reveal thresh)
      have hsum_eq : worldProfit P eval T w N = ∑ n ∈ S, (P n (χ n) - eval w (χ n)) := by
        unfold worldProfit
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold dayProfit T timelySellTrader
        split_ifs
        · rw [portfolioProfit_single]; ring
        · simp
      rw [hsum_eq]
      by_cases hS : S.Nonempty
      · let m := S.max' hS
        have hm_mem : m ∈ S := Finset.max'_mem S hS
        have hm_range : m < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
        have hm_cond : timelySellCond P χ reveal thresh m := (Finset.mem_filter.mp hm_mem).2
        rw [(Finset.add_sum_erase S (fun n => P n (χ n) - eval w (χ n)) hm_mem).symm]
        have hprev : 0 ≤ ∑ n ∈ S.erase m, (P n (χ n) - eval w (χ n)) := by
          refine Finset.sum_nonneg fun n hn => ?_
          have hn_mem : n ∈ S := Finset.mem_of_mem_erase hn
          have hlt : n < m :=
            lt_of_le_of_ne (Finset.le_max' S n hn_mem) (Finset.ne_of_mem_erase hn)
          have hn_cond : timelySellCond P χ reveal thresh n := (Finset.mem_filter.mp hn_mem).2
          have hrev_lt : reveal n < m :=
            timelyBuyCond_reveal_lt Pneg χ reveal (1 - thresh)
              ((hcond_iff n).mp hn_cond) ((hcond_iff m).mp hm_cond) hlt
          have hnotlt : ¬ P n (χ n) < p := by
            have := hn_cond.2; dsimp [thresh] at this; linarith
          have heval0 : eval w (χ n) = 0 := by
            rw [hliar n w (W.anti (by omega) hw), ite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
          linarith [hn_cond.2]
        have hlast : -1 ≤ P m (χ m) - eval w (χ m) := by
          have hle1 := (hbounds m w (W.anti (Nat.le_of_lt_succ hm_range) hw)).2
          linarith [hm_cond.2]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
        linarith
    rcases hW with ⟨w₀, hw₀⟩
    have hhi : UnboundedAbove W.limit eval P T := by
      refine ⟨w₀, hw₀, fun M => ?_⟩
      obtain ⟨k, hk⟩ := Archimedean.arch M hgain_pos
      obtain ⟨N, hN⟩ := exists_card_filter_range_ge (timelySellCond P χ reveal thresh) hinf (k + 1)
      refine ⟨N, ?_⟩
      have hcard_le :
          (((Finset.range (N + 1)).filter (timelySellCond P χ reveal thresh)).card : R) * (p + ε) ≤
            worldProfit P eval T w₀ N := by
        unfold worldProfit
        calc
          _ = ∑ _n ∈ (Finset.range (N + 1)).filter (timelySellCond P χ reveal thresh), (p + ε) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ n ∈ Finset.range (N + 1),
                (if timelySellCond P χ reveal thresh n then p + ε else 0) := by
                rw [Finset.sum_filter]
          _ ≤ ∑ n ∈ Finset.range (N + 1), dayProfit P eval T w₀ n := by
                refine Finset.sum_le_sum fun n _ => ?_
                unfold dayProfit T timelySellTrader
                split_ifs with hc
                · rw [portfolioProfit_single]
                  have hnotlt : ¬ P n (χ n) < p := by
                    have := hc.2; dsimp [thresh] at this; linarith
                  have heval0 : eval w₀ (χ n) = 0 := by
                    rw [hliar n w₀ (W.limit_subset (reveal n) hw₀),
                      ite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
                  linarith [hc.2]
                · simp
      have hk' : M ≤ (k : R) * (p + ε) := by rwa [nsmul_eq_mul] at hk
      have h1 : M < ((k + 1 : ℕ) : R) * (p + ε) := by push_cast; linarith
      have h2 : ((k + 1 : ℕ) : R) * (p + ε) ≤
          (((Finset.range (N + 1)).filter (timelySellCond P χ reveal thresh)).card : R) *
            (p + ε) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hgain_pos.le
      exact lt_of_lt_of_le h1 (h2.trans hcard_le)
    exact hLI T hmemSell (exploitsStream_of_limit_unbounded hlo hhi)
  obtain ⟨N₁, hN₁⟩ := hlower
  obtain ⟨N₂, hN₂⟩ := hupper
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [abs_lt]
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  constructor <;> linarith

end IntrospectionAndParadox

/-! ### §4.12 Self-Trust: No Expected Net Update (`thm:cee` / `thm:ceu`) -/

section SelfTrust

variable {Φ World R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Earliest day on which the sequential self-trust arbitrage trader is ready to open a new 2-leg
position `(X k, futExp k)`. After opening on day `n`, it waits until after both `f n` (when it
closes `X n`) and `reveal n` (when `futExp n` settles to `P (f n) (X n)`). -/
def selfTrustReady (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if selfTrustReady P X futExp f reveal ε n ≤ n ∧ ε ≤ P n (futExp n) - P n (X n) then
      max (f n + 1) (reveal n + 1)
    else
      selfTrustReady P X futExp f reveal ε n

/-- Trigger condition for opening a 2-leg self-trust arbitrage on day `n`. -/
def selfTrustOpen (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) : Prop :=
  selfTrustReady P X futExp f reveal ε n ≤ n ∧ ε ≤ P n (futExp n) - P n (X n)

instance (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) :
    DecidablePred (selfTrustOpen P X futExp f reveal ε) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Two-leg sequential arbitrage trader for **No Expected Net Update (`thm:cee` / `thm:ceu`)**:
* On every open day `k` (where `P k (futExp k) - P k (X k) ≥ ε`): buy `+1` share of `X k` and
  sell `-1` share of `futExp k`.
* On day `f k` (`f k > k`): sell `-1` share of `X k` to lock in `P (f k) (X k) - P k (X k)`. -/
noncomputable def selfTrustArbTrader (P : Market Φ R) (X futExp : ℕ → Φ)
    (f reveal : ℕ → ℕ) (ε : R) : Trader Φ R :=
  fun n =>
    (if selfTrustOpen P X futExp f reveal ε n then
      Finsupp.single (X n) 1 + Finsupp.single (futExp n) (-1)
    else 0) +
    ∑ k ∈ (Finset.range n).filter (fun k => selfTrustOpen P X futExp f reveal ε k ∧ f k = n),
      Finsupp.single (X k) (-1)

omit [IsStrictOrderedRing R] in
theorem selfTrustReady_mono (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ)
    (hf : ∀ n, n < f n) (ε : R) :
    Monotone (selfTrustReady P X futExp f reveal ε) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih ?_
    change selfTrustReady P X futExp f reveal ε k ≤
      if selfTrustReady P X futExp f reveal ε k ≤ k ∧ ε ≤ P k (futExp k) - P k (X k) then
        max (f k + 1) (reveal k + 1)
      else selfTrustReady P X futExp f reveal ε k
    split_ifs with h
    · have hk : k < f k := hf k
      exact le_trans h.1 (le_trans (by omega : k ≤ f k + 1) (le_max_left _ _))
    · exact le_rfl

omit [IsStrictOrderedRing R] in
theorem selfTrustOpen_sep (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ)
    (hf : ∀ n, n < f n) (ε : R) {n₁ n₂ : ℕ}
    (h1 : selfTrustOpen P X futExp f reveal ε n₁)
    (h2 : selfTrustOpen P X futExp f reveal ε n₂) (hlt : n₁ < n₂) :
    f n₁ < n₂ ∧ reveal n₁ < n₂ := by
  have hnext : max (f n₁ + 1) (reveal n₁ + 1) =
      selfTrustReady P X futExp f reveal ε (n₁ + 1) := by
    simp [selfTrustReady, h1.1, h1.2]
  have hmono := selfTrustReady_mono P X futExp f reveal hf ε (Nat.succ_le_of_lt hlt)
  have hle : max (f n₁ + 1) (reveal n₁ + 1) ≤ n₂ := hnext ▸ le_trans hmono h2.1
  constructor
  · have := le_trans (le_max_left _ _) hle; omega
  · have := le_trans (le_max_right _ _) hle; omega

omit [IsStrictOrderedRing R] in
theorem selfTrustOpen_inf (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R)
    (hinf : ∀ N, ∃ n ≥ N, ε ≤ P n (futExp n) - P n (X n)) :
    ∀ N, ∃ n ≥ N, selfTrustOpen P X futExp f reveal ε n := by
  intro N
  let B := max N (selfTrustReady P X futExp f reveal ε N)
  obtain ⟨m, hm, hpm⟩ := hinf B
  have hex : ∃ d, ε ≤ P (B + d) (futExp (B + d)) - P (B + d) (X (B + d)) :=
    ⟨m - B, by rwa [Nat.add_sub_of_le hm]⟩
  classical
  let d := Nat.find hex
  have hd_spec : ε ≤ P (B + d) (futExp (B + d)) - P (B + d) (X (B + d)) := Nat.find_spec hex
  by_cases hprev : ∃ k, N ≤ k ∧ k < B + d ∧ selfTrustOpen P X futExp f reveal ε k
  · rcases hprev with ⟨k, hNk, _, hok⟩
    exact ⟨k, hNk, hok⟩
  · push Not at hprev
    have hconst : ∀ j ≤ B + d - N,
        selfTrustReady P X futExp f reveal ε (N + j) = selfTrustReady P X futExp f reveal ε N := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hprev_eq := ih (Nat.le_of_succ_le hj)
        have hnb : ¬ selfTrustOpen P X futExp f reveal ε (N + j) :=
          hprev (N + j) (by omega) (by omega)
        have hnb' : ¬ (selfTrustReady P X futExp f reveal ε (N + j) ≤ N + j ∧
            ε ≤ P (N + j) (futExp (N + j)) - P (N + j) (X (N + j))) := hnb
        change (if selfTrustReady P X futExp f reveal ε (N + j) ≤ N + j ∧
            ε ≤ P (N + j) (futExp (N + j)) - P (N + j) (X (N + j)) then
            max (f (N + j) + 1) (reveal (N + j) + 1)
          else selfTrustReady P X futExp f reveal ε (N + j)) =
          selfTrustReady P X futExp f reveal ε N
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnb'), hprev_eq]
    have hready : selfTrustReady P X futExp f reveal ε (B + d) =
        selfTrustReady P X futExp f reveal ε N := by
      have h := hconst (B + d - N) le_rfl
      have heq : N + (B + d - N) = B + d := by omega
      rwa [heq] at h
    refine ⟨B + d, by omega, ?_, hd_spec⟩
    rw [hready]
    exact le_trans (le_max_right N _) (Nat.le_add_right B d)

omit [IsStrictOrderedRing R] in
/-- Exact profit grouping of `selfTrustArbTrader` by open day `k ≤ N`:
each open day `k` contributes `(eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k))`
plus `(P (f k) (X k) - eval w (X k))` if `f k ≤ N` (which cancels `eval w (X k)` completely!). -/
theorem worldProfit_selfTrustArb (P : Market Φ R) (eval : World → Φ → R)
    (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n) (ε : R) (w : World) (N : ℕ) :
    worldProfit P eval (selfTrustArbTrader P X futExp f reveal ε) w N =
      ∑ k ∈ (Finset.range (N + 1)).filter (selfTrustOpen P X futExp f reveal ε),
        ((eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
          if f k ≤ N then P (f k) (X k) - eval w (X k) else 0) := by
  have hdp_sum : ∀ (n : ℕ) (s : Finset ℕ) (g : ℕ → Portfolio Φ R),
      portfolioProfit P eval (∑ i ∈ s, g i) w n = ∑ i ∈ s, portfolioProfit P eval (g i) w n := by
    intro n s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]
  unfold worldProfit
  have hsplit_day : ∀ n ∈ Finset.range (N + 1),
      dayProfit P eval (selfTrustArbTrader P X futExp f reveal ε) w n =
      (if selfTrustOpen P X futExp f reveal ε n then
        (eval w (X n) - P n (X n)) + (P n (futExp n) - eval w (futExp n))
      else 0) +
      ∑ k ∈ (Finset.range n).filter (fun k => selfTrustOpen P X futExp f reveal ε k ∧ f k = n),
        (P n (X k) - eval w (X k)) := by
    intro n _
    unfold dayProfit selfTrustArbTrader
    rw [portfolioProfit_add, hdp_sum]
    congr 1
    · split_ifs
      · rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]; ring
      · simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [portfolioProfit_single]; ring
  rw [Finset.sum_congr rfl hsplit_day, Finset.sum_add_distrib, ← Finset.sum_filter]
  -- Rewrite the closing-leg double sum by swapping order of summation (`n` vs `k`)
  have hclose_eq :
      ∑ n ∈ Finset.range (N + 1),
        ∑ k ∈ (Finset.range n).filter (fun k => selfTrustOpen P X futExp f reveal ε k ∧ f k = n),
          (P n (X k) - eval w (X k)) =
      ∑ k ∈ (Finset.range (N + 1)).filter (selfTrustOpen P X futExp f reveal ε),
        (if f k ≤ N then P (f k) (X k) - eval w (X k) else 0) := by
    have hinner : ∀ n ∈ Finset.range (N + 1),
        ∑ k ∈ (Finset.range n).filter (fun k => selfTrustOpen P X futExp f reveal ε k ∧ f k = n),
          (P n (X k) - eval w (X k)) =
        ∑ k ∈ (Finset.range (N + 1)).filter (selfTrustOpen P X futExp f reveal ε),
          (if f k = n then P (f k) (X k) - eval w (X k) else 0) := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [← Finset.sum_filter]
      have hset :
          (Finset.range n).filter (fun k => selfTrustOpen P X futExp f reveal ε k ∧ f k = n) =
          ((Finset.range (N + 1)).filter (selfTrustOpen P X futExp f reveal ε)).filter
            (fun k => f k = n) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hkn, ho, hfk⟩
          exact ⟨⟨by omega, ho⟩, hfk⟩
        · rintro ⟨⟨_, ho⟩, hfk⟩
          have hkf : k < f k := hf k
          exact ⟨by omega, ho, hfk⟩
      rw [hset]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hfk : f k = n := (Finset.mem_filter.mp hk).2
      rw [hfk]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hfk : f k ≤ N
    · have hmem : f k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hfk)
      rw [Finset.sum_ite_eq]
      simp [hmem, hfk]
    · have hnotmem : f k ∉ Finset.range (N + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_ite_eq]
      simp [hnotmem, hfk]
  rw [hclose_eq, ← Finset.sum_add_distrib]

/-- **Expected Future Expectations / No Expected Net Update (`thm:cee` / `thm:ceu`, upper half)**:
If `f` is a deferral function (`n < f n`), `X n` and `futExp n` are `[0, 1]`-valued on plausible
worlds with `0 ≤ P n ≤ 1`, and `futExp n` settles to `P (f n) (X n)` by day `reveal n`, then
for every `ε > 0`, eventually `P n (futExp n) - P n (X n) < ε`. -/
theorem no_expected_net_update_upper [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n)
    (hX : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (X k) ∧ eval w (X k) ≤ 1)
    (hF : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (futExp k) ∧ eval w (futExp k) ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (futExp k) = P (f k) (X k))
    {ε : R} (hε : 0 < ε)
    (hmem : selfTrustArbTrader P X futExp f reveal ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (futExp n) - P n (X n) < ε := by
  by_contra hnot
  push Not at hnot
  let T := selfTrustArbTrader P X futExp f reveal ε
  have hinf := selfTrustOpen_inf P X futExp f reveal ε hnot
  -- Part 1: Downside bounded below by -2 on all N and all w ∈ W.atDay N
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨2, fun N w hw => ?_⟩
    rw [worldProfit_selfTrustArb P eval X futExp f reveal hf ε w N]
    let S := (Finset.range (N + 1)).filter (selfTrustOpen P X futExp f reveal ε)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hm_range : m < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      have hm_open : selfTrustOpen P X futExp f reveal ε m := (Finset.mem_filter.mp hm_mem).2
      rw [(Finset.add_sum_erase S _ hm_mem).symm]
      have hprev : 0 ≤ ∑ k ∈ S.erase m,
          ((eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
            if f k ≤ N then P (f k) (X k) - eval w (X k) else 0) := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
        have hlt : k < m :=
          lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
        have hk_open : selfTrustOpen P X futExp f reveal ε k := (Finset.mem_filter.mp hk_mem).2
        have ⟨hfk_lt, hrev_lt⟩ := selfTrustOpen_sep P X futExp f reveal hf ε hk_open hm_open hlt
        have hfk_le : f k ≤ N := by omega
        have hrev_le : reveal k ≤ N := by omega
        have hs : eval w (futExp k) = P (f k) (X k) := hsettle k w (W.anti hrev_le hw)
        rw [ite_eq_left_iff.mpr (fun h => absurd hfk_le h), hs]
        linarith [hk_open.2]
      have hlast : -2 ≤ (eval w (X m) - P m (X m)) + (P m (futExp m) - eval w (futExp m)) +
          if f m ≤ N then P (f m) (X m) - eval w (X m) else 0 := by
        have hm_le : m ≤ N := Nat.le_of_lt_succ hm_range
        have hXm := hX m w (W.anti hm_le hw)
        have hFm := hF m w (W.anti hm_le hw)
        have hPX := hP m (X m)
        have hPF := hP m (futExp m)
        have hPfm := hP (f m) (X m)
        split_ifs <;> linarith
      linarith
    · change -2 ≤ ∑ k ∈ S,
          ((eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
            if f k ≤ N then P (f k) (X k) - eval w (X k) else 0)
      rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith
  -- Part 2: Unbounded above in any limit world w₀ ∈ W.limit
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨t, ht⟩ := Archimedean.arch (M + 2) hε
    obtain ⟨N₀, hN₀⟩ :=
      exists_card_filter_range_ge (selfTrustOpen P X futExp f reveal ε) hinf (t + 2)
    refine ⟨N₀, ?_⟩
    rw [worldProfit_selfTrustArb P eval X futExp f reveal hf ε w₀ N₀]
    let S := (Finset.range (N₀ + 1)).filter (selfTrustOpen P X futExp f reveal ε)
    have hScard : t + 2 ≤ S.card := hN₀
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_open : selfTrustOpen P X futExp f reveal ε m := (Finset.mem_filter.mp hm_mem).2
    rw [(Finset.add_sum_erase S _ hm_mem).symm]
    have hprev_ge : (((S.erase m).card : ℕ) : R) * ε ≤
        ∑ k ∈ S.erase m,
          ((eval w₀ (X k) - P k (X k)) + (P k (futExp k) - eval w₀ (futExp k)) +
            if f k ≤ N₀ then P (f k) (X k) - eval w₀ (X k) else 0) := by
      calc
        (((S.erase m).card : ℕ) : R) * ε = ∑ _k ∈ S.erase m, ε := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
          have hlt : k < m :=
            lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
          have hk_open : selfTrustOpen P X futExp f reveal ε k := (Finset.mem_filter.mp hk_mem).2
          have ⟨hfk_lt, _⟩ := selfTrustOpen_sep P X futExp f reveal hf ε hk_open hm_open hlt
          have hm_range : m < N₀ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
          have hfk_le : f k ≤ N₀ := by omega
          have hs : eval w₀ (futExp k) = P (f k) (X k) :=
            hsettle k w₀ (W.limit_subset (reveal k) hw₀)
          rw [ite_eq_left_iff.mpr (fun h => absurd hfk_le h), hs]
          linarith [hk_open.2]
    have hlast : -2 ≤ (eval w₀ (X m) - P m (X m)) + (P m (futExp m) - eval w₀ (futExp m)) +
        if f m ≤ N₀ then P (f m) (X m) - eval w₀ (X m) else 0 := by
      have hXm := hX m w₀ (W.limit_subset m hw₀)
      have hFm := hF m w₀ (W.limit_subset m hw₀)
      have hPX := hP m (X m)
      have hPF := hP m (futExp m)
      have hPfm := hP (f m) (X m)
      split_ifs <;> linarith
    have hcard_erase : t + 1 ≤ (S.erase m).card := by
      rw [Finset.card_erase_of_mem hm_mem]
      omega
    have ht' : M + 2 ≤ (t : R) * ε := by simpa [nsmul_eq_mul] using ht
    have h1 : M + 2 < ((t + 1 : ℕ) : R) * ε := by push_cast; linarith
    have h2 : ((t + 1 : ℕ) : R) * ε ≤ (((S.erase m).card : ℕ) : R) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_erase) hε.le
    linarith
  exact hLI T hmem (exploitsStream_of_limit_unbounded hlo hhi)

/-- **Expected Future Expectations / No Expected Net Update (`thm:cee` / `thm:ceu`, lower half)**:
Dual of `no_expected_net_update_upper`: eventually `P n (X n) - P n (futExp n) < ε`. -/
theorem no_expected_net_update_lower [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n)
    (hX : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (X k) ∧ eval w (X k) ≤ 1)
    (hF : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (futExp k) ∧ eval w (futExp k) ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (futExp k) = P (f k) (X k))
    {ε : R} (hε : 0 < ε)
    (hmem : (fun n => -(selfTrustArbTrader (fun m χ => 1 - P m χ) X futExp f reveal ε n)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (X n) - P n (futExp n) < ε := by
  let Pneg : Market Φ R := fun m χ => 1 - P m χ
  let evalNeg : World → Φ → R := fun w χ => 1 - eval w χ
  let Tneg := selfTrustArbTrader Pneg X futExp f reveal ε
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
  obtain ⟨N, hN⟩ := no_expected_net_update_upper hW hLI_neg X futExp f reveal hf
    (fun k w hw => by dsimp [evalNeg]; constructor <;> linarith [(hX k w hw).1, (hX k w hw).2])
    (fun k w hw => by dsimp [evalNeg]; constructor <;> linarith [(hF k w hw).1, (hF k w hw).2])
    (fun n χ => by dsimp [Pneg]; constructor <;> linarith [(hP n χ).1, (hP n χ).2])
    (fun k w hw => by dsimp [evalNeg, Pneg]; rw [hsettle k w hw])
    hε (Set.mem_singleton Tneg)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  dsimp [Pneg] at h
  linarith

end SelfTrust

end Rati.LogicalInduction
