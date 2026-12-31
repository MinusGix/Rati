/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.MarketGuarantee

/-!
# One Method for All Speeds

The market of `TrackerMarket` with steps `1 / 8, 1 / 16, …` keeps up through calm and busy times,
with wealth shared out by any prior on dates, such as `slowPrior`. It is told neither the accuracy
`ε` to aim for, nor how fast values change, nor when that changes.

* **`follows_changing_speeds`**: with high probability, every value is followed to within about `ε`
  during every stretch of askings in which it moves at most `2 * ε ^ 3 / (3 * gain ^ 2)` between
  consecutive askings, for all stretches and all `ε` at once.
* **`follows_changing_speeds_on_average`**: the expected squared error is at most `ε ^ 2` for each
  asking up to a speed of `ε ^ 3 / gain ^ 2`. This is the speed that `speed_limit` allows a tracker
  that is told `ε` in advance.

Each stretch also pays for its start: a term of the order of `gain ^ 2 / ε ^ 2`, since a slow
tracker may start far off, and a term proportional to the logarithm of the number of earlier
askings. `noticing_costs_log` in `CalmThenChange` shows that a term of the second kind is
unavoidable.
-/

namespace Rati.Values.TrackerMarket

open scoped BigOperators
open Rati.LogicalInduction.AdaptiveBanditOmniprediction Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues

section AllSpeeds

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Steps `1 / 8, 1 / 16, …`, down to `1 / 2 ^ (m + 3)`. -/
def halving (m : ℕ) (j : Fin (m + 1)) : ℚ := (1 / 2) ^ (j.1 + 3)

/-- Starting wealths `1 / 2, 1 / 4, …`: slower trackers start with less. -/
def headStart (m : ℕ) (j : Fin (m + 1)) : ℕ := j.1 + 1

theorem headStart_sum_le (m : ℕ) : ∑ j, (1 / 2 : ℚ) ^ headStart m j ≤ 1 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ (j + 1) = 1 - (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  simp only [headStart]
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℚ) ^ (j + 1)), h]
  linarith [show (0 : ℚ) ≤ (1 / 2) ^ (m + 1) by positivity]

theorem halving_bounds (m : ℕ) (j : Fin (m + 1)) : 0 < halving m j ∧ halving m j ≤ 1 / 8 := by
  refine ⟨by unfold halving; positivity, ?_⟩
  rw [halving, pow_add]
  have := pow_le_one₀ (n := j.1) (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
  linarith

/-- Some step fits a given scale up to a factor `2`, and its tracker does not start too poor. -/
private theorem exists_halving {M : ℕ} {g y : ℚ} (hg : 0 < g) (hy : 0 < y) (hfast : 8 * y ≤ g)
    (hslow : g ≤ 16 * 2 ^ M * y) :
    ∃ j : Fin (M + 1), y ≤ halving M j * g ∧ halving M j * g ≤ 2 * y ∧
      headStart M j ≤ Nat.log 2 ⌈g / (4 * y)⌉₊ := by
  obtain ⟨j, hlow, hhigh⟩ : ∃ j : Fin (M + 1), y ≤ halving M j * g ∧ halving M j * g ≤ 2 * y := by
    by_contra hcon
    push Not at hcon
    have key : ∀ j, (hj : j < M + 1) → y ≤ halving M ⟨j, hj⟩ * g := fun j => by
      induction j with
      | zero =>
        intro _
        simp only [halving]
        norm_num
        linarith
      | succ j ih =>
        intro hj
        have h1 := hcon ⟨j, by omega⟩ (ih (by omega))
        have h2 : halving M ⟨j + 1, hj⟩ = halving M ⟨j, by omega⟩ / 2 := by
          simp only [halving]
          rw [show j + 1 + 3 = j + 3 + 1 by ring, pow_succ]
          ring
        rw [h2]
        linarith
    have h1 := hcon ⟨M, by omega⟩ (key M (by omega))
    have h2 : halving M ⟨M, by omega⟩ * 2 ^ M = 1 / 8 := by
      simp only [halving]
      rw [pow_add, mul_right_comm, ← mul_pow]
      norm_num
    have h3 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℚ) < 2 ^ M)
    nlinarith
  refine ⟨j, hlow, hhigh, Nat.le_log_of_pow_le one_lt_two ?_⟩
  have h1 : (2 : ℚ) ^ headStart M j ≤ g / (4 * y) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : halving M j * 2 ^ headStart M j = 1 / 4 := by
      rw [halving, headStart, show j.1 + 3 = j.1 + 1 + 2 by ring, pow_add, mul_right_comm,
        ← mul_pow]
      norm_num
    have h3 := mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℚ) ≤ 2 ^ headStart M j)
    nlinarith
  exact_mod_cast h1.trans (Nat.le_ceil _)

/-- **Changing Speeds**: forecast by the market of trackers with steps `1 / 8, 1 / 16, …`, sharing
wealth by any prior `D` on starting points, without any knowledge of how fast values change, or when
that changes. With probability at least `1 - ∑ i, (1 / 2) ^ ℓ i`, the following holds for all
questions `i`, all stretches of askings of `i` and all `ε` together. If during the stretch the value
moves at most `2 * ε ^ 3 / (3 * gain i ^ 2)` between consecutive askings, then the squared errors of
the forecasts in it add up to at most `ε ^ 2` for each asking, plus a term that depends on the
length of the stretch not at all, and on its starting point `m` only through `D.bits m`.

So every calm or busy stretch is followed at the accuracy that its own speed allows. The speed
`speed_limit` allows a tracker that is told `ε` in advance is `ε ^ 3 / gain i ^ 2`. The condition
`gain i ≤ 20 * 2 ^ M * ε ^ 2` says that the slowest tracker is slow enough for `ε`. -/
theorem follows_changing_speeds {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} (M : ℕ)
    (D : DatePrior) {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hg : ∀ i, 1 ≤ gain i) (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (ℓ : ι → ℕ)
    (T : ℕ) :
    let F := quote q gain (halving M) (headStart M) D.sharing
    let good := orderly q gain (halving M) (headStart M) D val ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i m e (ε : ℚ), e ≤ T → 0 < ε → 10 * ε ^ 2 ≤ gain i →
      gain i ≤ 20 * 2 ^ M * ε ^ 2 →
      (∀ t ∈ window q i (m + 1) e h,
        shift q val val t (before h t) ≤ 2 * ε ^ 3 / (3 * gain i ^ 2)) →
      ∑ t ∈ window q i m e h, (F t (before h t) - val t (before h t)) ^ 2 ≤
        ε ^ 2 * (window q i m e h).card + 16 * gain i ^ 2 / (15 * ε ^ 2) +
          2 * gain i ^ 2 * (ℓ i + Nat.log 2 ⌈gain i / (5 * ε ^ 2)⌉₊ + D.bits m) +
            2 / 3 * gain i * max 2 (gain i) *
              (Nat.log 2 ⌈gain i / (5 * ε ^ 2)⌉₊ + D.bits m) := by
  intro F good
  obtain ⟨hprob, hgood⟩ := stretch_error_le D (halving_bounds M) (headStart_sum_le M) hg hα hY
    hanch hval ℓ T
  refine ⟨hprob, fun h hh i m e ε he hε hfast hslow hmove => ?_⟩
  have hg0 : 0 < gain i := by linarith [hg i]
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨j, hlow, hhigh, hbit'⟩ := exists_halving (M := M) hg0 (by positivity : 0 < 5 / 4 * ε ^ 2)
    (by linarith) (by linarith)
  refine (hgood h hh i j m e he).trans ?_
  set a := halving M j with ha
  have ha0 : 0 < a := (halving_bounds M j).1
  set y := a * gain i with hy
  have hy0 : 0 < y := by positivity
  set n : ℚ := ((window q i m e h).card : ℚ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hfee : ∑ t ∈ window q i (m + 1) e h, fee a (gain i) (shift q val val t (before h t)) ≤
      n * (20 / 27 * ε ^ 6 / y ^ 2) := by
    have hsub : ((window q i (m + 1) e h).card : ℚ) ≤ n := by
      rw [hn]
      exact_mod_cast Finset.card_le_card fun t ht => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨h1, (Nat.le_succ m).trans h2, h3⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsub (by positivity))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => (min_le_right _ _).trans ?_
    have h1 : gain i * shift q val val t (before h t) / a ≤ 2 / 3 * ε ^ 3 / y := by
      rw [div_le_div_iff₀ ha0 hy0]
      calc _ ≤ gain i * (2 * ε ^ 3 / (3 * gain i ^ 2)) * y := by
            gcongr
            exact hmove t ht
        _ = _ := by
            rw [hy]
            field_simp
    have h2 := pow_le_pow_left₀
      (div_nonneg (mul_nonneg hg0.le (shift_nonneg q val val t (before h t))) ha0.le) h1 2
    calc _ ≤ 5 / 3 * (2 / 3 * ε ^ 3 / y) ^ 2 := by linarith
      _ = _ := by
          field_simp
          ring
  have hmain : y / 3 + 20 / 27 * ε ^ 6 / y ^ 2 ≤ ε ^ 2 := by
    obtain ⟨z, hz⟩ : ∃ z, y = z * ε ^ 2 := ⟨y / ε ^ 2, by field_simp⟩
    have hz1 : 5 / 4 ≤ z := by
      rw [hz] at hlow
      exact le_of_mul_le_mul_right hlow hε2
    have hz2 : z ≤ 5 / 2 := by
      rw [hz] at hhigh
      exact le_of_mul_le_mul_right (hhigh.trans (le_of_eq (by ring))) hε2
    have hz0 : 0 < z := by linarith
    have h1 : 20 / 27 * ε ^ 6 / y ^ 2 = 20 / (27 * z ^ 2) * ε ^ 2 := by
      rw [hz]
      field_simp
    have h2 : z / 3 + 20 / (27 * z ^ 2) ≤ 1 := by
      rw [div_add_div _ _ (by norm_num) (by positivity), div_le_one (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz2)) hz0.le,
        mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz2)]
    rw [h1, hz]
    nlinarith
  have hstart : 4 * gain i / (3 * a) * entry q gain (halving M) (headStart M) D val i j m e
      (pathPrefix he h) ≤ 16 * gain i ^ 2 / (15 * ε ^ 2) := by
    have h1 : entry q gain (halving M) (headStart M) D val i j m e (pathPrefix he h) ≤ 1 :=
      (entry_le q hg _ _ D hval i j m e _).trans (by split_ifs <;> norm_num)
    refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hbit : (headStart M j : ℚ) ≤ Nat.log 2 ⌈gain i / (5 * ε ^ 2)⌉₊ := by
    rw [show 5 * ε ^ 2 = 4 * (5 / 4 * ε ^ 2) by ring]
    exact_mod_cast hbit'
  have h1 := mul_le_mul_of_nonneg_left hmain hn0
  have h2 := mul_le_mul_of_nonneg_left hbit
    (by positivity : 0 ≤ 2 * gain i ^ 2 + 2 / 3 * gain i * max 2 (gain i))
  linarith

omit [Fintype ι] in
/-- **Changing Speeds, on Average**: the same method, with a bound on the expected squared errors.
Take the askings of question `i` from number `m` on. If between them the value moves at most
`ε ^ 3 / gain i ^ 2` at a time, then the expected squared errors of the forecasts add up to at most
`ε ^ 2` for each asking, plus a term that does not depend on their number.

This is the speed that `speed_limit` allows a tracker that is told `ε` in advance. The term for the
start is much smaller than in `follows_changing_speeds`, since nothing is paid for confidence. -/
theorem follows_changing_speeds_on_average {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ}
    (M : ℕ) (D : DatePrior) {val : (t : ℕ) → (Fin t → Bool) → ℚ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hg : ∀ i, 1 ≤ gain i) (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (i : ι)
    (m T : ℕ) {ε : ℚ} (hε : 0 < ε) (hfast : 64 / 5 * ε ^ 2 ≤ gain i)
    (hslow : gain i ≤ 128 / 5 * 2 ^ M * ε ^ 2)
    (hmove : ∀ h : Fin T → Bool, ∀ t ∈ window q i (m + 1) T h,
      shift q val val t (before h t) ≤ ε ^ 3 / gain i ^ 2) :
    let F := quote q gain (halving M) (headStart M) D.sharing
    let P := law (fun t h₀ => Y t h₀ (F t h₀)) T
    ∑ h, P h * ∑ t ∈ window q i m T h, (F t (before h t) - val t (before h t)) ^ 2 ≤
      ε ^ 2 * ∑ h, P h * (window q i m T h).card + 5 * gain i ^ 2 / (8 * ε ^ 2) +
        1 / 2 * gain i * max 2 (gain i) *
          (Nat.log 2 ⌈5 * gain i / (32 * ε ^ 2)⌉₊ + D.bits m) := by
  intro F P
  have hg0 : 0 < gain i := by linarith [hg i]
  obtain ⟨j, hlow, hhigh, hbit⟩ := exists_halving (M := M) hg0 (by positivity : 0 < 8 / 5 * ε ^ 2)
    (by linarith) (by linarith)
  have hmain := stretch_mean_error_le D (halving_bounds M) (headStart_sum_le M) hg hα hY hanch hval
    i j m T
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (F t h₀) ∧ Y t h₀ (F t h₀) ≤ 1 := fun t h₀ => by
    have := price_in_unit (market_sound q hg (halving M) (headStart M) D.sharing_bounds t h₀
      (q t h₀))
    exact hY t h₀ _ this.1 this.2
  have hP0 : ∀ h, 0 ≤ P h := law_nonneg hr T
  have hP1 : ∑ h, P h = 1 := law_sum_one _ T
  set a := halving M j with ha
  have ha0 : 0 < a := (halving_bounds M j).1
  set y := a * gain i with hy
  have hy0 : 0 < y := by positivity
  have hcost : y / 4 + 5 / 4 * ε ^ 6 / y ^ 2 ≤ ε ^ 2 := by
    have hε2 : 0 < ε ^ 2 := by positivity
    obtain ⟨z, hz⟩ : ∃ z, y = z * ε ^ 2 := ⟨y / ε ^ 2, by field_simp⟩
    have hz1 : 8 / 5 ≤ z := by
      rw [hz] at hlow
      exact le_of_mul_le_mul_right hlow hε2
    have hz2 : z ≤ 16 / 5 := by
      rw [hz] at hhigh
      refine le_of_mul_le_mul_right (hhigh.trans (le_of_eq (by ring))) hε2
    have h1 : 5 / 4 * ε ^ 6 / y ^ 2 = 5 / (4 * z ^ 2) * ε ^ 2 := by
      rw [hz]
      field_simp
    have h2 : z / 4 + 5 / (4 * z ^ 2) ≤ 1 := by
      have hz0 : 0 < z := by linarith
      rw [div_add_div _ _ (by norm_num) (by positivity), div_le_one (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz2)) hz0.le,
        mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz2)]
    rw [h1, hz]
    nlinarith
  have hentry0 : ∀ h : Fin T → Bool,
      entry q gain (halving M) (headStart M) D val i j m T h ≤ 1 := fun h =>
    (entry_le q hg _ _ D hval i j m T h).trans (by split_ifs <;> norm_num)
  have hstart : gain i / a ≤ 5 * gain i ^ 2 / (8 * ε ^ 2) := by
    rw [div_le_div_iff₀ ha0 (by positivity)]
    nlinarith
  have hpoint : ∀ h : Fin T → Bool, y * (window q i m T h).card / 4 +
      3 / 4 * ∑ t ∈ window q i (m + 1) T h, fee a (gain i) (shift q val val t (before h t)) +
        gain i / a * entry q gain (halving M) (headStart M) D val i j m T h ≤
          ε ^ 2 * (window q i m T h).card + 5 * gain i ^ 2 / (8 * ε ^ 2) := fun h => by
    have hfee : ∑ t ∈ window q i (m + 1) T h, fee a (gain i) (shift q val val t (before h t)) ≤
        (window q i m T h).card * (5 / 3 * ε ^ 6 / y ^ 2) := by
      have hsub : ((window q i (m + 1) T h).card : ℚ) ≤ (window q i m T h).card := by
        exact_mod_cast Finset.card_le_card fun t ht => by
          obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨h1, (Nat.le_succ m).trans h2, h3⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hsub (by positivity))
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun t ht => (min_le_right _ _).trans ?_
      have h1 : gain i * shift q val val t (before h t) / a ≤ ε ^ 3 / y := by
        rw [div_le_div_iff₀ ha0 hy0]
        calc _ ≤ gain i * (ε ^ 3 / gain i ^ 2) * y := by
              gcongr
              exact hmove h t ht
          _ = _ := by
              rw [hy]
              field_simp
      have h2 := pow_le_pow_left₀
        (div_nonneg (mul_nonneg hg0.le (shift_nonneg q val val t (before h t))) ha0.le) h1 2
      calc _ ≤ 5 / 3 * (ε ^ 3 / y) ^ 2 := by linarith
        _ = _ := by
            field_simp
    have h1 := mul_le_mul_of_nonneg_left hcost
      (Nat.cast_nonneg (α := ℚ) (window q i m T h).card)
    have h2 := (mul_le_of_le_one_right (div_nonneg hg0.le ha0.le) (hentry0 h)).trans hstart
    have h3 : 3 / 4 * ((window q i m T h).card * (5 / 3 * ε ^ 6 / y ^ 2)) =
        (window q i m T h).card * (5 / 4 * ε ^ 6 / y ^ 2) := by ring
    linarith
  have hbits : (headStart M j : ℚ) ≤ Nat.log 2 ⌈5 * gain i / (32 * ε ^ 2)⌉₊ := by
    rw [show 5 * gain i / (32 * ε ^ 2) = gain i / (4 * (8 / 5 * ε ^ 2)) by
      field_simp
      ring]
    exact_mod_cast hbit
  refine hmain.trans (add_le_add ?_ ?_)
  · calc _ ≤ ∑ h, P h * (ε ^ 2 * (window q i m T h).card + 5 * gain i ^ 2 / (8 * ε ^ 2)) :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hpoint h) (hP0 h)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, hP1, one_mul, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun h _ => by ring
  · refine mul_le_mul_of_nonneg_left (add_le_add_left hbits _) (by positivity)

end AllSpeeds

end Rati.Values.TrackerMarket
