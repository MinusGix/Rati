/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Basic
import Rati.LogicalInduction.Market
import Rati.LogicalInduction.Online
import Rati.Values.TrackerMarket

/-!
# Markets in This Library

Constructions of this library that are markets in the sense of `Rati.Market.Basic`.

* **`isLogicalInductorStream_of_clears`**: prices at which finitely many traders with budgets cannot
  win together, in any plausible world, form a logical inductor for these traders.
* **`mwuWeights_eq_weight`**: the weights of the multiplicative-weights market maker are a weighing.
* **`trackerRun_wealth`**: the trackers of `TrackerMarket` form a market that clears.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. Logical induction -/

section LogicalInduction

open Rati.LogicalInduction Rati.LogicalInduction.Online

variable {Φ World I R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype I]
  {W : WorldStream World} {eval : World → Φ → R} {P : Rati.LogicalInduction.Market Φ R}
  {T : I → Trader Φ R} {share budget : I → R}

/-- If the prices never let the traders win together, in any world that is still plausible, then no
trader's profit exceeds the budgets of all, weighted by their shares, divided by its own share. -/
theorem worldProfit_le_of_clears (hs : ∀ i, 0 < share i)
    (hclear : ∀ n, ∀ w ∈ W.atDay n, ∑ i, share i * dayProfit P eval (T i) w n ≤ 0)
    (hbudget : ∀ i N, ∀ w ∈ W.atDay N, 0 ≤ budget i + worldProfit P eval (T i) w N) (i : I) (N : ℕ)
    {w : World} (hw : w ∈ W.atDay N) :
    worldProfit P eval (T i) w N ≤ (∑ i, share i * budget i) / share i - budget i := by
  have htotal : ∑ i, share i * worldProfit P eval (T i) w N ≤ 0 := by
    simp only [worldProfit, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos fun n hn =>
      hclear n w (W.anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hw)
  have hone : share i * (budget i + worldProfit P eval (T i) w N) ≤ ∑ i, share i * budget i := by
    calc _ ≤ ∑ i, share i * (budget i + worldProfit P eval (T i) w N) :=
          Finset.single_le_sum (f := fun i => share i * (budget i + worldProfit P eval (T i) w N))
            (fun i _ => mul_nonneg (hs i).le (hbudget i N w hw)) (Finset.mem_univ i)
      _ ≤ _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          linarith
  rw [le_sub_iff_add_le, le_div_iff₀ (hs i)]
  linarith

/-- **A Market That Clears Is a Logical Inductor for Its Traders**: if the prices never let finitely
many traders win together, and each has a budget it never overdraws, then none of them exploits the
market. -/
theorem isLogicalInductorStream_of_clears (hs : ∀ i, 0 < share i)
    (hclear : ∀ n, ∀ w ∈ W.atDay n, ∑ i, share i * dayProfit P eval (T i) w n ≤ 0)
    (hbudget : ∀ i N, ∀ w ∈ W.atDay N, 0 ≤ budget i + worldProfit P eval (T i) w N) :
    IsLogicalInductorStream W eval (Set.range T) P := by
  rintro _ ⟨i, rfl⟩ ⟨-, hup⟩
  obtain ⟨N, w, hw, h⟩ := hup ((∑ i, share i * budget i) / share i - budget i)
  exact absurd (worldProfit_le_of_clears hs hclear hbudget i N hw) (not_le.mpr h)

omit [LinearOrder R] [IsStrictOrderedRing R] [Fintype I] in
/-- The weights of the multiplicative-weights market maker are those of a market made by weighing.
-/
theorem mwuWeights_eq_weight (η : R) (loss : ℕ → I → R) (t : ℕ) (i : I) :
    mwuWeights η loss t i = Run.weight (fun _ => 1) (fun t i => 1 - η * loss t i) t i := by
  induction t with
  | zero => simp [mwuWeights, Run.weight]
  | succ t ih =>
    rw [mwuWeights, ih, Run.weight, Run.weight, Finset.prod_range_succ, mul_assoc]

end LogicalInduction

/-! ## §2. Trackers of changing values -/

section Trackers

open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.TrackerMarket
open Rati.LogicalInduction.PerformativeOmniprediction Rati.LogicalInduction.BanditDefensiveLI

variable {J ι : Type*} [Fintype J] [Nonempty J] [DecidableEq ι]

/-- The run of the market for question `i` along the answers `h`. Rounds with other questions change
nothing. -/
def trackerRun (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (tax : ℕ → ℚ) {T : ℕ} (h : Fin T → Bool) (i : ι) : Run J ℚ where
  share j := (1 / 2) ^ bits j
  factor t j := if ht : t < T then
    if i = q t (pathPrefix ht.le h) then
      1 + bet (gain i) (market q gain step bits tax t (pathPrefix ht.le h) i)
        (boolToRat (h ⟨t, ht⟩)) j else 1 else 1
  tax t := if ht : t < T then
    if i = q t (pathPrefix ht.le h) then tax (asked (one q) i t (pathPrefix ht.le h)) else 0 else 0

/-- **The Trackers Form a Market in the General Sense**: their wealth is that of `trackerRun`, and
it clears. So the general bounds on wealth apply to them. -/
theorem trackerRun_wealth (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {tax : ℕ → ℚ} (htax : ∀ n, 0 ≤ tax n ∧ tax n < 1) {T : ℕ}
    (h : Fin T → Bool) (i : ι) :
    (∀ t, ∀ ht : t ≤ T, ∀ j, (trackerRun q gain step bits tax h i).wealth t j =
      (market q gain step bits tax t (pathPrefix ht h) i j).2) ∧
      (trackerRun q gain step bits tax h i).Clears := by
  have hsnoc : ∀ t (ht : t < T), pathPrefix (Nat.succ_le_of_lt ht) h =
      Fin.snoc (α := fun _ => Bool) (pathPrefix ht.le h) (h ⟨t, ht⟩) := fun t ht => by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      rfl
  have hwealth : ∀ t, ∀ ht : t ≤ T, ∀ j, (trackerRun q gain step bits tax h i).wealth t j =
      (market q gain step bits tax t (pathPrefix ht h) i j).2 := fun t => by
    induction t with
    | zero => exact fun _ _ => rfl
    | succ t ih =>
      intro ht j
      have hlt : t < T := Nat.lt_of_succ_le ht
      rw [Run.wealth]
      beta_reduce
      rw [ih hlt.le j, hsnoc t hlt, market_snoc]
      simp only [trackerRun, hlt, ↓reduceDIte]
      by_cases hq : i = q t (pathPrefix hlt.le h)
      · simp only [ite_eq_left hq]
        rfl
      · simp only [ite_eq_right hq]
        ring
  refine ⟨hwealth, fun j => by simp only [trackerRun]; positivity, fun t j => ?_, fun t => ?_,
    fun t => ?_⟩
  · simp only [trackerRun]
    split_ifs with ht hq
    · linarith [bet_ge (market_sound q hg step bits htax t (pathPrefix ht.le h) i) (hg i)
        (boolToRat_in_unit (h ⟨t, ht⟩)) j]
    · exact zero_le_one
    · exact zero_le_one
  · simp only [trackerRun]
    split_ifs with ht hq
    · exact ⟨(htax _).1, (htax _).2.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · by_cases ht : t < T
    · by_cases hq : i = q t (pathPrefix ht.le h)
      · have h1 := bets_cancel (market_sound q hg step bits htax t (pathPrefix ht.le h) i) (gain i)
          (boolToRat (h ⟨t, ht⟩))
        simp only [hwealth t ht.le]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h1.le
        simp only [trackerRun, ht, ↓reduceDIte, ite_eq_left hq]
      · refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
        simp only [trackerRun, ht, ↓reduceDIte, ite_eq_right hq, mul_one]
    · refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      simp only [trackerRun, ht, ↓reduceDIte, mul_one]

/-- The bound on a tracker's wealth in `TrackerMarket.wealth_le`, from the general theorem. -/
theorem tracker_wealth_le (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {tax : ℕ → ℚ} (htax : ∀ n, 0 ≤ tax n ∧ tax n < 1) (t : ℕ)
    (h : Fin t → Bool) (i : ι) (j : J) :
    (market q gain step bits tax t h i j).2 ≤ ∑ j, (1 / 2) ^ bits j := by
  obtain ⟨hwealth, hclears⟩ := trackerRun_wealth q hg step bits htax h i
  have h1 := hclears.wealth_le t j
  rwa [hwealth t le_rfl j, pathPrefix_refl] at h1

end Trackers

end Rati.Market
