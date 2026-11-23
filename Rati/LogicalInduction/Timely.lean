/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Core

/-!
# Timely Learning, Calibration, and Recurring Unbiasedness (`arXiv:1609.03543` §4.2–§4.3)

This module formalizes the sequence-level learning and statistical calibration properties of
Logical Inductors, completely `ℝ`-free over any Archimedean ordered ring/field `R` (e.g. `ℚ`):

1. **Timely Provability & Disproof Induction (§4.2, `thm:provind`)**:
   * `timely_provability_induction`: Given *any* sequence of claims `φ : ℕ → Φ` where `φ k` is
     eventually proven by some (arbitrarily fast-growing) day `reveal k`, a logical inductor
     learns to assign `P n (φ n) > 1 - ε` in a *timely manner* (on day `n`, outpacing deduction
     by `reveal n - n`).
   * `timely_disproof_induction`: Dual theorem for disprovable sequences (`P n (ψ n) < ε`).
2. **Recurring Unbiasedness & Calibration (§4.3, `thm:recurringunbiasedness`, `thm:simcal`)**:
   * `recurring_unbiasedness`: For any divergent weighting `wt : ℕ → R`, the weighted bias
     `(∑ wt i * (P i (φ i) - truth i)) / (∑ wt i)` cannot stay bounded away from `0`; in
     particular, if it converges, it converges to `0`.
   * `recurring_calibration`: Instantiating `wt i := ctsIndBetween δ a b (P i (φ i))` yields
     calibration in `[a, b]` on any divergent fuzzy subsequence.
-/

namespace Rati.LogicalInduction

/-! ### §4.2 Timely Learning (Provability & Disproof Induction) -/

section TimelyLearning

variable {Φ World R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Earliest day on which the sequential timely-buy trader is allowed to place its next purchase.
After buying `φ n` on day `n`, it waits until `max (n + 1) (reveal n + 1)` so that `φ n` is
guaranteed settled before another share is bought. -/
def timelyNextReady (P : Market Φ R) (φ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if timelyNextReady P φ reveal thresh n ≤ n ∧ P n (φ n) ≤ thresh then
      max (n + 1) (reveal n + 1)
    else
      timelyNextReady P φ reveal thresh n

/-- Predicate indicating whether the sequential timely-buy trader buys `φ n` on day `n`. -/
def timelyBuyCond (P : Market Φ R) (φ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) (n : ℕ) : Prop :=
  timelyNextReady P φ reveal thresh n ≤ n ∧ P n (φ n) ≤ thresh

instance (P : Market Φ R) (φ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) :
    DecidablePred (timelyBuyCond P φ reveal thresh) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Sequential wait-until-verified buyer for Timely Provability Induction (`thm:provind`). -/
noncomputable def timelyBuyTrader (P : Market Φ R) (φ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) :
    Trader Φ R :=
  fun n => if timelyBuyCond P φ reveal thresh n then Finsupp.single (φ n) 1 else 0

omit [CommRing R] [IsStrictOrderedRing R] in
theorem timelyNextReady_mono (P : Market Φ R) (φ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) :
    Monotone (timelyNextReady P φ reveal thresh) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih ?_
    change timelyNextReady P φ reveal thresh k ≤
      if timelyNextReady P φ reveal thresh k ≤ k ∧ P k (φ k) ≤ thresh then
        max (k + 1) (reveal k + 1)
      else timelyNextReady P φ reveal thresh k
    split_ifs with h
    · exact le_trans h.1 (le_trans (Nat.le_succ k) (le_max_left _ _))
    · exact le_rfl

omit [CommRing R] [IsStrictOrderedRing R] in
theorem timelyBuyCond_reveal_lt (P : Market Φ R) (φ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R)
    {n₁ n₂ : ℕ} (h1 : timelyBuyCond P φ reveal thresh n₁)
    (h2 : timelyBuyCond P φ reveal thresh n₂) (hlt : n₁ < n₂) :
    reveal n₁ < n₂ := by
  have hnext : max (n₁ + 1) (reveal n₁ + 1) = timelyNextReady P φ reveal thresh (n₁ + 1) := by
    simp [timelyNextReady, h1.1, h1.2]
  have hmono := timelyNextReady_mono P φ reveal thresh (Nat.succ_le_of_lt hlt)
  have hle : reveal n₁ + 1 ≤ n₂ :=
    le_trans (le_max_right (n₁ + 1) (reveal n₁ + 1)) (hnext ▸ le_trans hmono h2.1)
  omega

omit [CommRing R] [IsStrictOrderedRing R] in
theorem timelyBuyCond_inf (P : Market Φ R) (φ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, P n (φ n) ≤ thresh) :
    ∀ N : ℕ, ∃ n ≥ N, timelyBuyCond P φ reveal thresh n := by
  intro N
  let B := max N (timelyNextReady P φ reveal thresh N)
  obtain ⟨m, hm, hpm⟩ := hinf B
  have hex : ∃ d : ℕ, P (B + d) (φ (B + d)) ≤ thresh :=
    ⟨m - B, by rwa [Nat.add_sub_of_le hm]⟩
  classical
  let d := Nat.find hex
  have hd_spec : P (B + d) (φ (B + d)) ≤ thresh := Nat.find_spec hex
  have hd_min : ∀ j < d, ¬ P (B + j) (φ (B + j)) ≤ thresh := fun j hj => Nat.find_min hex hj
  -- If any day in [N, B + d) bought, we are already done; otherwise nextReady stays ≤ B ≤ B + d
  by_cases hprev : ∃ k, N ≤ k ∧ k < B + d ∧ timelyBuyCond P φ reveal thresh k
  · rcases hprev with ⟨k, hNk, _, hbk⟩
    exact ⟨k, hNk, hbk⟩
  · push Not at hprev
    have hconst : ∀ j ≤ B + d - N,
        timelyNextReady P φ reveal thresh (N + j) = timelyNextReady P φ reveal thresh N := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hprev_eq := ih (Nat.le_of_succ_le hj)
        have hlt : N + j < B + d := by omega
        have hnbuy : ¬ timelyBuyCond P φ reveal thresh (N + j) := hprev (N + j) (by omega) hlt
        have hnc : ¬ (timelyNextReady P φ reveal thresh (N + j) ≤ N + j ∧
            P (N + j) (φ (N + j)) ≤ thresh) := hnbuy
        change (if timelyNextReady P φ reveal thresh (N + j) ≤ N + j ∧
            P (N + j) (φ (N + j)) ≤ thresh then
            max (N + j + 1) (reveal (N + j) + 1)
          else timelyNextReady P φ reveal thresh (N + j)) =
          timelyNextReady P φ reveal thresh N
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnc), hprev_eq]
    have hready : timelyNextReady P φ reveal thresh (B + d) =
        timelyNextReady P φ reveal thresh N := by
      have h := hconst (B + d - N) le_rfl
      have heq : N + (B + d - N) = B + d := by omega
      rwa [heq] at h
    refine ⟨B + d, by omega, ?_, hd_spec⟩
    rw [hready]
    exact le_trans (le_max_right N _) (Nat.le_add_right B d)

/-- **Timely Provability Induction (`thm:provind`, `arXiv:1609.03543`)**:
If `φ : ℕ → Φ` is a sequence of claims where each `φ k` is nonnegatively valued on all plausible
worlds and eventually proven (`eval w (φ k) = 1` on `W.atDay (reveal k)`), and `P` is a logical
inductor against the sequential wait-until-verified buyer `timelyBuyTrader`, then for every
`ε > 0`, eventually `1 - ε < P n (φ n)`—outpacing deduction by arbitrarily large `reveal n - n`. -/
theorem timely_provability_induction [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (φ : ℕ → Φ) (reveal : ℕ → ℕ)
    (hnonneg : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (φ k))
    (hproven : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (φ k) = 1)
    {ε : R} (hε : 0 < ε)
    (hmem : timelyBuyTrader P φ reveal (1 - ε) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε < P n (φ n) := by
  by_contra hnot
  push Not at hnot
  let thresh : R := 1 - ε
  let T := timelyBuyTrader P φ reveal thresh
  have hinf : ∀ N, ∃ n ≥ N, timelyBuyCond P φ reveal thresh n :=
    timelyBuyCond_inf P φ reveal thresh hnot
  -- Part 1: Bounded below by -1 across all N and all w ∈ W.atDay N
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨1, fun N w hw => ?_⟩
    let S := (Finset.range (N + 1)).filter (timelyBuyCond P φ reveal thresh)
    have hsum_eq : worldProfit P eval T w N =
        ∑ n ∈ S, (eval w (φ n) - P n (φ n)) := by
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
      have hm_cond : timelyBuyCond P φ reveal thresh m := (Finset.mem_filter.mp hm_mem).2
      have hsplit : ∑ n ∈ S, (eval w (φ n) - P n (φ n)) =
          (eval w (φ m) - P m (φ m)) + ∑ n ∈ S.erase m, (eval w (φ n) - P n (φ n)) :=
        (Finset.add_sum_erase S (fun n => eval w (φ n) - P n (φ n)) hm_mem).symm
      rw [hsplit]
      have hprev_nonneg : 0 ≤ ∑ n ∈ S.erase m, (eval w (φ n) - P n (φ n)) := by
        refine Finset.sum_nonneg fun n hn => ?_
        have hne : n ≠ m := Finset.ne_of_mem_erase hn
        have hn_mem : n ∈ S := Finset.mem_of_mem_erase hn
        have hn_le : n ≤ m := Finset.le_max' S n hn_mem
        have hlt : n < m := lt_of_le_of_ne hn_le hne
        have hn_cond : timelyBuyCond P φ reveal thresh n := (Finset.mem_filter.mp hn_mem).2
        have hrev_lt : reveal n < m := timelyBuyCond_reveal_lt P φ reveal thresh hn_cond hm_cond hlt
        have hrev_le : reveal n ≤ N := by omega
        have heval1 : eval w (φ n) = 1 := hproven n w (W.anti hrev_le hw)
        have hp : P n (φ n) ≤ 1 - ε := hn_cond.2
        linarith
      have hlast : -1 ≤ eval w (φ m) - P m (φ m) := by
        have hm_le : m ≤ N := Nat.le_of_lt_succ hm_range
        have hnn : 0 ≤ eval w (φ m) := hnonneg m w (W.anti hm_le hw)
        have hp : P m (φ m) ≤ 1 - ε := hm_cond.2
        linarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith
  -- Part 2: Unbounded above in any limit world w₀ ∈ W.limit
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨k, hk⟩ := Archimedean.arch M hε
    obtain ⟨N, hN⟩ := exists_card_filter_range_ge (timelyBuyCond P φ reveal thresh) hinf (k + 1)
    refine ⟨N, ?_⟩
    have hlower :
        (((Finset.range (N + 1)).filter (timelyBuyCond P φ reveal thresh)).card : R) * ε ≤
          worldProfit P eval T w₀ N := by
      unfold worldProfit
      calc
        (((Finset.range (N + 1)).filter (timelyBuyCond P φ reveal thresh)).card : R) * ε
            = ∑ _n ∈ (Finset.range (N + 1)).filter (timelyBuyCond P φ reveal thresh), ε := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ n ∈ Finset.range (N + 1),
              (if timelyBuyCond P φ reveal thresh n then ε else 0) := by
              rw [Finset.sum_filter]
        _ ≤ ∑ n ∈ Finset.range (N + 1), dayProfit P eval T w₀ n := by
              refine Finset.sum_le_sum fun n _ => ?_
              unfold dayProfit T timelyBuyTrader
              split_ifs with hc
              · rw [portfolioProfit_single, one_mul]
                have heval1 : eval w₀ (φ n) = 1 := hproven n w₀ (W.limit_subset (reveal n) hw₀)
                have hp : P n (φ n) ≤ 1 - ε := hc.2
                linarith
              · simp
    have hk' : M ≤ (k : R) * ε := by simpa [nsmul_eq_mul] using hk
    have h1 : M < ((k + 1 : ℕ) : R) * ε := by
      calc
        M ≤ (k : R) * ε := hk'
        _ < (k : R) * ε + ε := lt_add_of_pos_right _ hε
        _ = ((k + 1 : ℕ) : R) * ε := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : R) * ε ≤
        (((Finset.range (N + 1)).filter (timelyBuyCond P φ reveal thresh)).card : R) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hε.le
    exact lt_of_lt_of_le h1 (h2.trans hlower)
  exact hLI T hmem (exploitsStream_of_limit_unbounded hlo hhi)

/-- Earliest day on which the sequential timely-sell trader is allowed to place its next sale. -/
def timelySellNextReady (P : Market Φ R) (ψ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if timelySellNextReady P ψ reveal thresh n ≤ n ∧ thresh ≤ P n (ψ n) then
      max (n + 1) (reveal n + 1)
    else
      timelySellNextReady P ψ reveal thresh n

/-- Predicate indicating whether the sequential timely-sell trader sells `ψ n` on day `n`. -/
def timelySellCond (P : Market Φ R) (ψ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) (n : ℕ) : Prop :=
  timelySellNextReady P ψ reveal thresh n ≤ n ∧ thresh ≤ P n (ψ n)

instance (P : Market Φ R) (ψ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) :
    DecidablePred (timelySellCond P ψ reveal thresh) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Sequential wait-until-refuted short-seller for Timely Disproof Induction (`thm:provind`). -/
noncomputable def timelySellTrader (P : Market Φ R) (ψ : ℕ → Φ) (reveal : ℕ → ℕ) (thresh : R) :
    Trader Φ R :=
  fun n => if timelySellCond P ψ reveal thresh n then Finsupp.single (ψ n) (-1) else 0

/-- **Timely Disproof Induction (`thm:provind`, dual)**:
If `ψ : ℕ → Φ` is a sequence of claims with `eval w (ψ k) ≤ 1` and eventually refuted
(`eval w (ψ k) = 0` on `W.atDay (reveal k)`), then eventually `P n (ψ n) < ε`. -/
theorem timely_disproof_induction [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    (ψ : ℕ → Φ) (reveal : ℕ → ℕ)
    (hleone : ∀ k, ∀ w ∈ W.atDay k, eval w (ψ k) ≤ 1)
    (hrefuted : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (ψ k) = 0)
    {ε : R} (hε : 0 < ε)
    (hmem : timelySellTrader P ψ reveal ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n (ψ n) < ε := by
  by_contra hnot
  push Not at hnot
  let Pneg : Market Φ R := fun n χ => 1 - P n χ
  have hnext_eq : ∀ n, timelySellNextReady P ψ reveal ε n =
      timelyNextReady Pneg ψ reveal (1 - ε) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [timelySellNextReady, timelyNextReady, Pneg, ih]
      have hiff : ε ≤ P n (ψ n) ↔ 1 - P n (ψ n) ≤ 1 - ε := by constructor <;> intro h <;> linarith
      simp [hiff]
  have hcond_iff : ∀ n, timelySellCond P ψ reveal ε n ↔
      timelyBuyCond Pneg ψ reveal (1 - ε) n := by
    intro n
    simp only [timelySellCond, timelyBuyCond, hnext_eq, Pneg]
    have hiff : ε ≤ P n (ψ n) ↔ 1 - P n (ψ n) ≤ 1 - ε := by constructor <;> intro h <;> linarith
    simp [hiff]
  have hinf : ∀ N, ∃ n ≥ N, timelySellCond P ψ reveal ε n := by
    intro N
    have hinf' := timelyBuyCond_inf Pneg ψ reveal (1 - ε)
      (fun M => let ⟨n, hn, hp⟩ := hnot M; ⟨n, hn, by dsimp [Pneg]; linarith⟩) N
    rcases hinf' with ⟨n, hn, hc⟩
    exact ⟨n, hn, (hcond_iff n).mpr hc⟩
  let T := timelySellTrader P ψ reveal ε
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨1, fun N w hw => ?_⟩
    let S := (Finset.range (N + 1)).filter (timelySellCond P ψ reveal ε)
    have hsum_eq : worldProfit P eval T w N = ∑ n ∈ S, (P n (ψ n) - eval w (ψ n)) := by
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
      have hm_cond : timelySellCond P ψ reveal ε m := (Finset.mem_filter.mp hm_mem).2
      have hsplit : ∑ n ∈ S, (P n (ψ n) - eval w (ψ n)) =
          (P m (ψ m) - eval w (ψ m)) + ∑ n ∈ S.erase m, (P n (ψ n) - eval w (ψ n)) :=
        (Finset.add_sum_erase S (fun n => P n (ψ n) - eval w (ψ n)) hm_mem).symm
      rw [hsplit]
      have hprev_nonneg : 0 ≤ ∑ n ∈ S.erase m, (P n (ψ n) - eval w (ψ n)) := by
        refine Finset.sum_nonneg fun n hn => ?_
        have hne : n ≠ m := Finset.ne_of_mem_erase hn
        have hn_mem : n ∈ S := Finset.mem_of_mem_erase hn
        have hlt : n < m := lt_of_le_of_ne (Finset.le_max' S n hn_mem) hne
        have hn_cond : timelySellCond P ψ reveal ε n := (Finset.mem_filter.mp hn_mem).2
        have hrev_lt : reveal n < m :=
          timelyBuyCond_reveal_lt Pneg ψ reveal (1 - ε)
            ((hcond_iff n).mp hn_cond) ((hcond_iff m).mp hm_cond) hlt
        have heval0 : eval w (ψ n) = 0 := hrefuted n w (W.anti (by omega) hw)
        linarith [hn_cond.2]
      have hlast : -1 ≤ P m (ψ m) - eval w (ψ m) := by
        have h1 : eval w (ψ m) ≤ 1 := hleone m w (W.anti (Nat.le_of_lt_succ hm_range) hw)
        linarith [hm_cond.2]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨k, hk⟩ := Archimedean.arch M hε
    obtain ⟨N, hN⟩ := exists_card_filter_range_ge (timelySellCond P ψ reveal ε) hinf (k + 1)
    refine ⟨N, ?_⟩
    have hlower :
        (((Finset.range (N + 1)).filter (timelySellCond P ψ reveal ε)).card : R) * ε ≤
          worldProfit P eval T w₀ N := by
      unfold worldProfit
      calc
        (((Finset.range (N + 1)).filter (timelySellCond P ψ reveal ε)).card : R) * ε
            = ∑ _n ∈ (Finset.range (N + 1)).filter (timelySellCond P ψ reveal ε), ε := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ n ∈ Finset.range (N + 1), (if timelySellCond P ψ reveal ε n then ε else 0) := by
              rw [Finset.sum_filter]
        _ ≤ ∑ n ∈ Finset.range (N + 1), dayProfit P eval T w₀ n := by
              refine Finset.sum_le_sum fun n _ => ?_
              unfold dayProfit T timelySellTrader
              split_ifs with hc
              · rw [portfolioProfit_single]
                have heval0 : eval w₀ (ψ n) = 0 := hrefuted n w₀ (W.limit_subset (reveal n) hw₀)
                linarith [hc.2]
              · simp
    have hk' : M ≤ (k : R) * ε := by simpa [nsmul_eq_mul] using hk
    have h1 : M < ((k + 1 : ℕ) : R) * ε := by
      calc
        M ≤ (k : R) * ε := hk'
        _ < (k : R) * ε + ε := lt_add_of_pos_right _ hε
        _ = ((k + 1 : ℕ) : R) * ε := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : R) * ε ≤
        (((Finset.range (N + 1)).filter (timelySellCond P ψ reveal ε)).card : R) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hε.le
    exact lt_of_lt_of_le h1 (h2.trans hlower)
  exact hLI T hmem (exploitsStream_of_limit_unbounded hlo hhi)

end TimelyLearning

/-! ### §4.3 Recurring Unbiasedness & Calibration -/

section Calibration

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A *divergent weighting* (`def:fuz`) is a sequence `wt : ℕ → R` with `0 ≤ wt i` whose partial
sums grow without bound. -/
structure DivergentWeighting (R : Type*) [Semiring R] [LinearOrder R] where
  /-- Weight assigned to day `i`. -/
  wt : ℕ → R
  /-- Weights are nonnegative. -/
  nonneg : ∀ i, 0 ≤ wt i
  /-- Partial sums diverge to `+∞`. -/
  diverges : ∀ M : R, ∃ N : ℕ, M < ∑ i ∈ Finset.range (N + 1), wt i

/-- Partial sum of weights through day `N`. -/
def weightSum (W : DivergentWeighting R) (N : ℕ) : R :=
  ∑ i ∈ Finset.range (N + 1), W.wt i

/-- Weighted average bias of market prices against ground truth through day `N`. -/
def weightedBias (P : Market Φ R) (φ : ℕ → Φ) (truth : ℕ → R)
    (W : DivergentWeighting R) (N : ℕ) : R :=
  (∑ i ∈ Finset.range (N + 1), W.wt i * (P i (φ i) - truth i)) / weightSum W N

/-- Weighted average ground-truth frequency through day `N`. -/
def weightedFreq (truth : ℕ → R) (W : DivergentWeighting R) (N : ℕ) : R :=
  (∑ i ∈ Finset.range (N + 1), W.wt i * truth i) / weightSum W N

/-- Sequence trader betting `± wt i` shares of `φ i` on day `i`. -/
noncomputable def sequenceBetTrader (φ : ℕ → Φ) (wt : ℕ → R) (sign : R) : Trader Φ R :=
  fun i => Finsupp.single (φ i) (sign * wt i)

/-- Helper: any finite prefix of `worldProfit` is uniformly bounded below. -/
private theorem prefix_min_bound (f : ℕ → R) (N₀ : ℕ) :
    ∃ B : R, 0 ≤ B ∧ ∀ N < N₀, -B ≤ f N := by
  induction N₀ with
  | zero => exact ⟨0, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N₀ ih =>
    rcases ih with ⟨B, hB0, hB⟩
    refine ⟨max B (-f N₀), le_trans hB0 (le_max_left _ _), fun N hN => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hN with hlt | rfl
    · exact le_trans (neg_le_neg (le_max_left _ _)) (hB N hlt)
    · have : -f N ≤ max B (-f N) := le_max_right _ _
      linarith

/-- **Recurring Unbiasedness (Upper Half, `thm:recurringunbiasedness`)**:
The weighted bias cannot remain `≥ ε > 0` for all sufficiently large `N`. -/
theorem recurring_unbiasedness_lt
    {S : Set World} (hS : S.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor S eval 𝒯 P)
    (φ : ℕ → Φ) (truth : ℕ → R) (W : DivergentWeighting R)
    (hdec : ∀ i, ∀ w ∈ S, eval w (φ i) = truth i)
    {ε : R} (hε : 0 < ε)
    (hmem : sequenceBetTrader φ W.wt (-1) ∈ 𝒯) :
    ∀ N₀ : ℕ, ∃ N ≥ N₀, weightedBias P φ truth W N < ε := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨N₀, hN₀⟩
  let T := sequenceBetTrader φ W.wt (-1)
  have hprof : ∀ w ∈ S, ∀ N,
      worldProfit P eval T w N = ∑ i ∈ Finset.range (N + 1), W.wt i * (P i (φ i) - truth i) := by
    intro w hw N
    unfold worldProfit
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dayProfit T sequenceBetTrader
    rw [portfolioProfit_single, hdec i w hw]
    ring
  have hwt_pos_after : ∀ N ≥ N₀, 0 < weightSum W N →
      ε * weightSum W N ≤ ∑ i ∈ Finset.range (N + 1), W.wt i * (P i (φ i) - truth i) := by
    intro N hN hpos
    exact (le_div_iff₀ hpos).mp (hN₀ N hN)
  obtain ⟨Npos, hNpos⟩ := W.diverges 0
  have hwt_mono : ∀ m n, m ≤ n → weightSum W m ≤ weightSum W n := by
    intro m n hmn
    unfold weightSum
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) (fun i _ _ => W.nonneg i)
  let N₁ := max N₀ Npos
  have hpos_ge : ∀ N ≥ N₁, 0 < weightSum W N :=
    fun N hN => lt_of_lt_of_le hNpos (hwt_mono Npos N (le_trans (le_max_right _ _) hN))
  obtain ⟨B, hB0, hB⟩ := prefix_min_bound
    (fun N => ∑ i ∈ Finset.range (N + 1), W.wt i * (P i (φ i) - truth i)) N₁
  apply hLI T hmem
  constructor
  · refine ⟨B, fun w hw N => ?_⟩
    rw [hprof w hw N]
    by_cases hN : N < N₁
    · exact hB N hN
    · push Not at hN
      have hpos := hpos_ge N hN
      have hge := hwt_pos_after N (le_trans (le_max_left _ _) hN) hpos
      have hnn : 0 ≤ ε * weightSum W N := mul_nonneg hε.le hpos.le
      linarith
  · rcases hS with ⟨w₀, hw₀⟩
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨N₂, hN₂⟩ := W.diverges (max (M / ε) 0)
    let N := max N₁ N₂
    refine ⟨N, ?_⟩
    rw [hprof w₀ hw₀ N]
    have hpos := hpos_ge N (le_max_left _ _)
    have hge := hwt_pos_after N (le_trans (le_max_left _ _) (le_max_left _ _)) hpos
    have hsum_gt : M / ε < weightSum W N :=
      lt_of_le_of_lt (le_max_left _ _)
        (lt_of_lt_of_le hN₂ (hwt_mono N₂ N (le_max_right _ _)))
    have hmul : M < ε * weightSum W N := by
      have h := (div_lt_iff₀ hε).mp hsum_gt
      linarith
    exact lt_of_lt_of_le hmul hge

/-- **Recurring Unbiasedness (Lower Half, `thm:recurringunbiasedness`)**:
The weighted bias cannot remain `≤ -ε` for all sufficiently large `N`. -/
theorem recurring_unbiasedness_gt
    {S : Set World} (hS : S.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor S eval 𝒯 P)
    (φ : ℕ → Φ) (truth : ℕ → R) (W : DivergentWeighting R)
    (hdec : ∀ i, ∀ w ∈ S, eval w (φ i) = truth i)
    {ε : R} (hε : 0 < ε)
    (hmem : sequenceBetTrader φ W.wt 1 ∈ 𝒯) :
    ∀ N₀ : ℕ, ∃ N ≥ N₀, -ε < weightedBias P φ truth W N := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨N₀, hN₀⟩
  let T := sequenceBetTrader φ W.wt 1
  have hprof : ∀ w ∈ S, ∀ N,
      worldProfit P eval T w N = ∑ i ∈ Finset.range (N + 1), W.wt i * (truth i - P i (φ i)) := by
    intro w hw N
    unfold worldProfit
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dayProfit T sequenceBetTrader
    rw [portfolioProfit_single, hdec i w hw]
    ring
  have hneg_sum : ∀ N,
      ∑ i ∈ Finset.range (N + 1), W.wt i * (truth i - P i (φ i)) =
        -(∑ i ∈ Finset.range (N + 1), W.wt i * (P i (φ i) - truth i)) := by
    intro N
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨Npos, hNpos⟩ := W.diverges 0
  have hwt_mono : ∀ m n, m ≤ n → weightSum W m ≤ weightSum W n := by
    intro m n hmn
    unfold weightSum
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) (fun i _ _ => W.nonneg i)
  let N₁ := max N₀ Npos
  have hpos_ge : ∀ N ≥ N₁, 0 < weightSum W N :=
    fun N hN => lt_of_lt_of_le hNpos (hwt_mono Npos N (le_trans (le_max_right _ _) hN))
  have hge_after : ∀ N ≥ N₁,
      ε * weightSum W N ≤ ∑ i ∈ Finset.range (N + 1), W.wt i * (truth i - P i (φ i)) := by
    intro N hN
    have hpos := hpos_ge N hN
    have hle := (div_le_iff₀ hpos).mp (hN₀ N (le_trans (le_max_left _ _) hN))
    rw [hneg_sum]
    linarith
  obtain ⟨B, hB0, hB⟩ := prefix_min_bound
    (fun N => ∑ i ∈ Finset.range (N + 1), W.wt i * (truth i - P i (φ i))) N₁
  apply hLI T hmem
  constructor
  · refine ⟨B, fun w hw N => ?_⟩
    rw [hprof w hw N]
    by_cases hN : N < N₁
    · exact hB N hN
    · push Not at hN
      have hpos := hpos_ge N hN
      have hge := hge_after N hN
      have hnn : 0 ≤ ε * weightSum W N := mul_nonneg hε.le hpos.le
      linarith
  · rcases hS with ⟨w₀, hw₀⟩
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨N₂, hN₂⟩ := W.diverges (max (M / ε) 0)
    let N := max N₁ N₂
    refine ⟨N, ?_⟩
    rw [hprof w₀ hw₀ N]
    have hge := hge_after N (le_max_left _ _)
    have hsum_gt : M / ε < weightSum W N :=
      lt_of_le_of_lt (le_max_left _ _)
        (lt_of_lt_of_le hN₂ (hwt_mono N₂ N (le_max_right _ _)))
    have hmul : M < ε * weightSum W N := by
      have h := (div_lt_iff₀ hε).mp hsum_gt
      linarith
    exact lt_of_lt_of_le hmul hge

/-- **Recurring Calibration (`thm:simcal`, `arXiv:1609.03543`)**:
On any divergent continuous-interval subsequence where `P i (φ i) ∈ (a, b)` (weighted by
`ctsIndBetween δ a b (P i (φ i))`), if the weighted truth frequency converges to `L`, then
`a ≤ L ≤ b`. -/
theorem recurring_calibration_limit
    {S : Set World} (hS : S.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductor S eval 𝒯 P)
    (φ : ℕ → Φ) (truth : ℕ → R) {δ a b L : R} (hδ : 0 < δ)
    (hdec : ∀ i, ∀ w ∈ S, eval w (φ i) = truth i)
    (hdiv : ∀ M : R, ∃ N : ℕ, M < ∑ i ∈ Finset.range (N + 1), ctsIndBetween δ a b (P i (φ i)))
    (hmemNeg : sequenceBetTrader φ (fun i => ctsIndBetween δ a b (P i (φ i))) (-1) ∈ 𝒯)
    (hmemPos : sequenceBetTrader φ (fun i => ctsIndBetween δ a b (P i (φ i))) 1 ∈ 𝒯)
    (hlim : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀,
      |weightedFreq truth
        ⟨fun i => ctsIndBetween δ a b (P i (φ i)), fun _ => ctsIndBetween_nonneg _ _ _ _, hdiv⟩
        N - L| < ε) :
    a ≤ L ∧ L ≤ b := by
  let W : DivergentWeighting R :=
    ⟨fun i => ctsIndBetween δ a b (P i (φ i)), fun _ => ctsIndBetween_nonneg _ _ _ _, hdiv⟩
  obtain ⟨Npos, hNpos⟩ := W.diverges 0
  have hwt_mono : ∀ m n, m ≤ n → weightSum W m ≤ weightSum W n := by
    intro m n hmn
    unfold weightSum
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) (fun i _ _ => W.nonneg i)
  have hprice_bounds : ∀ N ≥ Npos,
      a * weightSum W N ≤ ∑ i ∈ Finset.range (N + 1), W.wt i * P i (φ i) ∧
      ∑ i ∈ Finset.range (N + 1), W.wt i * P i (φ i) ≤ b * weightSum W N := by
    intro N _
    constructor
    · rw [weightSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hp : 0 < W.wt i
      · have hab := (mem_Ioo_of_ctsIndBetween_pos hδ hp).1
        nlinarith
      · have hz : W.wt i = 0 := le_antisymm (not_lt.mp hp) (W.nonneg i)
        simp [hz]
    · rw [weightSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hp : 0 < W.wt i
      · have hab := (mem_Ioo_of_ctsIndBetween_pos hδ hp).2
        nlinarith
      · have hz : W.wt i = 0 := le_antisymm (not_lt.mp hp) (W.nonneg i)
        simp [hz]
  constructor
  · by_contra hlt
    push Not at hlt
    let ε : R := (a - L) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := hlim ε hε
    obtain ⟨N, hN, hbias⟩ :=
      recurring_unbiasedness_lt hS hLI φ truth W hdec hε hmemNeg (max N₀ Npos)
    have hpos : 0 < weightSum W N :=
      lt_of_lt_of_le hNpos (hwt_mono Npos N (le_trans (le_max_right _ _) hN))
    have hfreq := (abs_lt.mp (hN₀ N (le_trans (le_max_left _ _) hN))).2
    have hpb := (hprice_bounds N (le_trans (le_max_right _ _) hN)).1
    have hsplit : weightedBias P φ truth W N =
        (∑ i ∈ Finset.range (N + 1), W.wt i * P i (φ i)) / weightSum W N -
          weightedFreq truth W N := by
      unfold weightedBias weightedFreq
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have ha_le : a ≤ (∑ i ∈ Finset.range (N + 1), W.wt i * P i (φ i)) / weightSum W N :=
      (le_div_iff₀ hpos).mpr hpb
    rw [hsplit] at hbias
    dsimp [ε] at hbias hfreq
    linarith
  · by_contra hgt
    push Not at hgt
    let ε : R := (L - b) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := hlim ε hε
    obtain ⟨N, hN, hbias⟩ :=
      recurring_unbiasedness_gt hS hLI φ truth W hdec hε hmemPos (max N₀ Npos)
    have hpos : 0 < weightSum W N :=
      lt_of_lt_of_le hNpos (hwt_mono Npos N (le_trans (le_max_right _ _) hN))
    have hfreq := (abs_lt.mp (hN₀ N (le_trans (le_max_left _ _) hN))).1
    have hpb := (hprice_bounds N (le_trans (le_max_right _ _) hN)).2
    have hsplit : weightedBias P φ truth W N =
        (∑ i ∈ Finset.range (N + 1), W.wt i * P i (φ i)) / weightSum W N -
          weightedFreq truth W N := by
      unfold weightedBias weightedFreq
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hb_ge : (∑ i ∈ Finset.range (N + 1), W.wt i * P i (φ i)) / weightSum W N ≤ b :=
      (div_le_iff₀ hpos).mpr hpb
    rw [hsplit] at hbias
    dsimp [ε] at hbias hfreq
    linarith

end Calibration

end Rati.LogicalInduction
