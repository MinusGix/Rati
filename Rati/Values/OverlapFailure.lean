/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.RareQuestions

/-!
# A Rare Group Inside a Large One

`RareQuestions` shows that the existing forecaster `perfStochForecast` charges every question for
its own rounds when one question is asked per round. This file shows that this fails when groups
overlap.

Group 0 is active at every round and group 1 only at the last `n` rounds. By then group 0 has large
errors of opposite sign in the two forecast bins. They balance at a forecast near `1 / 2`, and the
forecaster keeps choosing that balance point. Group 1's own errors are too small to move it far, so
if all `n` answers are yes, the forecast misses by about `1 / 2` each time.

* **`overlap_miss_ge`**: the squared calibration error of group 1 is at least `n ^ 2 / 10`, after
  a run whose length is at most quadratic in `n`.
* **`overlap_repaired`**: with the reweighted forecaster the same group pays at most `4 * n` times a
  harmonic number.
* **`no_overlap_miss_le`**: so no constant times the group's own count bounds it.

The forecaster is the one with the coarsest grid, `m = 0`, which has the two bins `0` and `1`.
-/

namespace Rati.Values.RareQuestions

open scoped BigOperators
open Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.BanditOmniprediction
open Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction

/-! ## §1. Weights for overlapping groups -/

section Active

variable {ι : Type*} [DecidableEq ι]

/-- Weights that select the active groups. -/
def active (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι) (t : ℕ) (h₀ : Fin t → Bool) : ℚ :=
  if i ∈ S t h₀ then 1 else 0

/-- With one group per round these are the weights of `one_question_miss_le`. -/
theorem active_singleton (q : (t : ℕ) → (Fin t → Bool) → ι) :
    active (fun t h₀ => {q t h₀}) = pick q := by
  funext i t h₀
  simp [active, pick, eq_comm]

/-- The errors kept by the existing forecaster are the calibration errors of the groups. -/
theorem perfStochState_active [Fintype ι] (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ)
    (i : ι) (k : Fin (m + 2)) (T : ℕ) (h : Fin T → Bool) :
    perfStochState (active S) m T h (i, k) =
      miss S (perfStochForecast (active S) m) m i k T h := by
  induction T with
  | zero => simp [perfStochState, miss, total, adaptQueryMartSum]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [perfStochState_snoc, miss, total_snoc, ← miss, ih]
    congr 1
    simp only [active, perfStochForecast]
    split_ifs <;> simp

end Active

/-! ## §2. The forecast on two bins -/

section TwoBins

private theorem tent_zero {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : tentWeight 0 0 p = 1 - p := by
  simp [tentWeight, gridPt, abs_of_nonneg h0, h1]

private theorem tent_one {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : tentWeight 0 1 p = p := by
  simp [tentWeight, gridPt, abs_of_nonpos (sub_nonpos.mpr h1), h0]

/-- The direction the forecaster looks at when the active groups' errors add up to `X` in bin 0 and
`Y` in bin 1. -/
private def tilt (X Y p : ℚ) : ℚ := X * tentWeight 0 0 p + Y * tentWeight 0 1 p

private theorem tilt_eq (X Y : ℚ) {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    tilt X Y p = X - p * (X - Y) := by
  rw [tilt, tent_zero h0 h1, tent_one h0 h1]
  ring

/-- The forecast for that direction, after `k` bisection steps. -/
private def balance (X Y : ℚ) (k : ℕ) : ℚ := defensiveForecast (tilt X Y) k

private theorem balance_eq {X Y : ℚ} (hX : 0 < X) (hY : Y < 0) (k : ℕ) :
    balance X Y k = (bisectIter (tilt X Y) 0 1 k).1 := by
  have h0 : ¬tilt X Y 0 ≤ 0 := by rw [tilt_eq X Y le_rfl zero_le_one]; linarith
  have h1 : ¬0 ≤ tilt X Y 1 := by rw [tilt_eq X Y zero_le_one le_rfl]; linarith
  simp only [balance, defensiveForecast, h0, h1, ↓reduceIte, bisectForecast]

/-- The forecast is the balance point `X / (X - Y)` rounded down by at most `1 / 2 ^ k`. -/
private theorem balance_bounds {X Y : ℚ} (hX : 0 < X) (hY : Y < 0) (k : ℕ) :
    0 ≤ balance X Y k ∧ balance X Y k + 1 / 2 ^ k ≤ 1 ∧ balance X Y k * (X - Y) ≤ X ∧
      X ≤ (balance X Y k + 1 / 2 ^ k) * (X - Y) := by
  obtain ⟨ha, hab, hb, hlen, hDa, hDb⟩ := bisectIter_invariant (tilt X Y) (lo := 0) (hi := 1)
    zero_le_one (by rw [tilt_eq X Y le_rfl zero_le_one]; linarith)
    (by rw [tilt_eq X Y zero_le_one le_rfl]; linarith) k
  rw [tilt_eq X Y ha (hab.trans hb)] at hDa
  rw [tilt_eq X Y (ha.trans hab) hb] at hDb
  have hb' : balance X Y k + 1 / 2 ^ k = (bisectIter (tilt X Y) 0 1 k).2 := by
    rw [balance_eq hX hY]
    linarith
  rw [hb', balance_eq hX hY]
  exact ⟨ha, hb, by linarith, by linarith⟩

/-- After the first bisection step the search stays on one side of `1 / 2`. -/
private theorem balance_side {X Y : ℚ} (hX : 0 < X) (hY : Y < 0) (k : ℕ) :
    (0 ≤ X + Y → 1 / 2 ≤ balance X Y (k + 1)) ∧
      (X + Y < 0 → balance X Y (k + 1) + 1 / 2 ^ (k + 1) ≤ 1 / 2) := by
  have key : (0 ≤ X + Y → 1 / 2 ≤ (bisectIter (tilt X Y) 0 1 (k + 1)).1) ∧
      (X + Y < 0 → (bisectIter (tilt X Y) 0 1 (k + 1)).2 ≤ 1 / 2) := by
    induction k with
    | zero =>
      have hhalf : tilt X Y (1 / 2) = (X + Y) / 2 := by
        rw [tilt_eq X Y (by norm_num) (by norm_num)]
        ring
      simp only [bisectIter, bisectStep, zero_add, hhalf]
      constructor <;> intro hs <;> split_ifs <;> dsimp only <;> linarith
    | succ k ih =>
      have hle := (bisectIter_bounds (tilt X Y) (lo := 0) (hi := 1) zero_le_one (k + 1)).2.1
      rw [bisectIter]
      dsimp only [bisectStep]
      constructor <;> intro hs
      · have := ih.1 hs
        split_ifs <;> dsimp only <;> linarith
      · have := ih.2 hs
        split_ifs <;> dsimp only <;> linarith
  have hlen := (bisectIter_bounds (tilt X Y) (lo := 0) (hi := 1) zero_le_one (k + 1)).2.2.2
  rw [balance_eq hX hY]
  exact ⟨key.1, fun hs => by linarith [key.2 hs]⟩

/-- The number of bisection steps is positive and not much larger than needed. -/
private theorem two_pow_steps {M : ℚ} (hM : 2 ≤ M) :
    ∃ k, bisectSteps M = k + 1 ∧ (2 : ℚ) ^ (k + 1) ≤ 2 * (M + 1) := by
  have h1M : ¬M ≤ 1 := by linarith
  refine ⟨Nat.log 2 ⌈M⌉₊, by simp only [bisectSteps, h1M, ↓reduceIte], ?_⟩
  have hpos : ⌈M⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (by linarith)).ne'
  have h1 : ((2 ^ Nat.log 2 ⌈M⌉₊ : ℕ) : ℚ) ≤ ⌈M⌉₊ := by
    exact_mod_cast Nat.pow_log_le_self 2 hpos
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
  push_cast at h1
  rw [pow_succ]
  linarith

/-- One round with group 0 alone. Its errors `x` and `y` have opposite signs and nearly cancel.
Answering against the sign of `x + y` keeps them nearly cancelling, never brings them closer
together, and pushes them apart whenever `x + y` was negative. -/
private theorem climb {x y : ℚ} (hM : 2 ≤ x - y) (hs : -1 ≤ x + y) (hs' : x + y < 1) :
    ∃ b, ∀ p, p = balance x y (bisectSteps (|x| + |y|)) → ∀ x' y',
      x' = x + (1 - p) * (boolToRat b - p) → y' = y + p * (boolToRat b - p) →
      (0 ≤ p ∧ p ≤ 1) ∧ x - y ≤ x' - y' ∧ -1 ≤ x' + y' ∧ x' + y' < 1 ∧
      (0 ≤ x + y → x' + y' ≤ x + y - 1 / 2) ∧
      (x + y < 0 → (x - y + 1) ^ 2 + 1 ≤ (x' - y' + 1) ^ 2) := by
  have hx : 0 < x := by linarith
  have hy : y < 0 := by linarith
  have habs : |x| + |y| = x - y := by rw [abs_of_pos hx, abs_of_neg hy]; ring
  obtain ⟨k, hk, hpow⟩ := two_pow_steps hM
  obtain ⟨h0, h1, -, -⟩ := balance_bounds hx hy (k + 1)
  obtain ⟨hr, hl⟩ := balance_side hx hy k
  have hw : (0 : ℚ) < 1 / 2 ^ (k + 1) := by positivity
  rcases le_or_gt 0 (x + y) with hsgn | hsgn
  · refine ⟨false, fun p hp x' y' hx' hy' => ?_⟩
    rw [habs, hk] at hp
    rw [← hp] at h0 h1 hr
    have := hr hsgn
    simp only [boolToRat, Bool.false_eq_true, ↓reduceIte] at hx' hy'
    refine ⟨⟨h0, by linarith⟩, by nlinarith, by nlinarith, by nlinarith, fun _ => by nlinarith,
      fun h => absurd h (not_lt.mpr hsgn)⟩
  · refine ⟨true, fun p hp x' y' hx' hy' => ?_⟩
    rw [habs, hk] at hp
    rw [← hp] at h0 h1 hl
    have hpw := hl hsgn
    simp only [boolToRat, ↓reduceIte] at hx' hy'
    have hgain : x - y + 1 / 2 ^ (k + 1) ≤ x' - y' := by nlinarith
    have hw1 : 1 ≤ 2 * (1 / 2 ^ (k + 1)) * (x - y + 1) := by
      rw [show 2 * (1 / 2 ^ (k + 1)) * (x - y + 1) = 2 * (x - y + 1) / 2 ^ (k + 1) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    refine ⟨⟨h0, by linarith⟩, by linarith, by nlinarith, by nlinarith,
      fun h => absurd hsgn (not_lt.mpr h), fun _ => by nlinarith⟩

/-- One round with both groups. If group 0's errors are far enough apart, the forecast stays
between `9 / 20` and `11 / 20` whatever group 1's errors `u` and `v` have become. -/
private theorem hold {n x y u v : ℚ} (hM : 22 * n + 30 ≤ x - y) (hs : -1 ≤ x + y)
    (hs' : x + y < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ n) :
    let p := balance (x + u + u) (y + v + v) (bisectSteps (|x + u| + |y + v| + (|u| + |v|)))
    9 / 20 ≤ p ∧ p ≤ 11 / 20 := by
  intro p
  have hX : 0 < x + u + u := by linarith
  have hY : y + v + v < 0 := by linarith
  have habs : |x + u| + |y + v| + (|u| + |v|) = x - y + 2 * u := by
    rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith), abs_of_nonneg hu, abs_of_nonneg hv]
    ring
  obtain ⟨h0, h1, hlo, hhi⟩ := balance_bounds hX hY
    (bisectSteps (|x + u| + |y + v| + (|u| + |v|)))
  change 0 ≤ p at h0
  change p * _ ≤ _ at hlo
  change _ ≤ (p + _) * _ at hhi
  have hw : 1 / 2 ^ bisectSteps (|x + u| + |y + v| + (|u| + |v|)) *
      (x + u + u - (y + v + v)) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    refine le_trans ?_ (le_two_pow_bisectSteps _)
    rw [habs]
    linarith
  have hN : 0 < x + u + u - (y + v + v) := by linarith
  constructor
  · refine le_of_mul_le_mul_right ?_ hN
    linarith
  · refine le_of_mul_le_mul_right ?_ hN
    linarith

end TwoBins

/-! ## §3. The run -/

section Run

/-- Group 0 is active at every round, group 1 from round `T₀` on. -/
def late (T₀ t : ℕ) (_ : Fin t → Bool) : Finset (Fin 2) :=
  if t < T₀ then {0} else {0, 1}

theorem asked_late_one (T₀ T : ℕ) (h : Fin T → Bool) : asked (late T₀) 1 T h = T - T₀ := by
  induction T with
  | zero => simp [asked]
  | succ T ih =>
    have : (1 : Fin 2) ∈ late T₀ T (Fin.init h) ↔ T₀ ≤ T := by
      unfold late
      split_ifs <;> simp <;> omega
    simp only [asked, ih, this]
    split_ifs <;> omega

/-- The errors after the answers `h`: group 1 has `u` and `v` in the two bins, and group 0 has
those and `x`, `y` on top. -/
private def Has (T₀ T : ℕ) (h : Fin T → Bool) (x y u v : ℚ) : Prop :=
  perfStochState (active (late T₀)) 0 T h (0, 0) = x + u ∧
  perfStochState (active (late T₀)) 0 T h (0, 1) = y + v ∧
  perfStochState (active (late T₀)) 0 T h (1, 0) = u ∧
  perfStochState (active (late T₀)) 0 T h (1, 1) = v

private theorem sum_bins (f : Fin 2 × Fin (0 + 2) → ℚ) :
    ∑ ik, f ik = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  exact congrArg₂ _ (Fin.sum_univ_two _) (Fin.sum_univ_two _)

/-- A round before group 1 appears. The new errors do not depend on when it will appear. -/
private theorem Has.early {T₀ T : ℕ} {h : Fin T → Bool} {x y : ℚ} (H : Has T₀ T h x y 0 0)
    (hT : T < T₀) (b : Bool) {p : ℚ} (hp : p = balance x y (bisectSteps (|x| + |y|)))
    (hpu : 0 ≤ p ∧ p ≤ 1) :
    Has T₀ (T + 1) (Fin.snoc h b) (x + (1 - p) * (boolToRat b - p))
      (y + p * (boolToRat b - p)) 0 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hF : adaptMultiCalAction (active (late T₀)) 0 (perfStochState (active (late T₀)) 0 T h)
      T h = p := by
    rw [hp, adaptMultiCalAction, balance]
    congr 1
    · funext q
      simp [adaptMultiCalDir, sum_bins, h1, h2, active, late, hT, tilt]
    · simp [defensivePrecision, sum_bins, h1, h2, h3, h4]
  simp only [Has, perfStochState_snoc, hF, h1, h2, h3, h4, tent_zero hpu.1 hpu.2,
    tent_one hpu.1 hpu.2]
  simp [active, late, hT]

/-- A round after group 1 has appeared. -/
private theorem Has.both {T₀ T : ℕ} {h : Fin T → Bool} {x y u v : ℚ} (H : Has T₀ T h x y u v)
    (hT : T₀ ≤ T) (b : Bool) {p : ℚ}
    (hp : p = balance (x + u + u) (y + v + v) (bisectSteps (|x + u| + |y + v| + (|u| + |v|))))
    (hpu : 0 ≤ p ∧ p ≤ 1) :
    Has T₀ (T + 1) (Fin.snoc h b) x y (u + (1 - p) * (boolToRat b - p))
      (v + p * (boolToRat b - p)) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hT' : ¬T < T₀ := not_lt.mpr hT
  have hF : adaptMultiCalAction (active (late T₀)) 0 (perfStochState (active (late T₀)) 0 T h)
      T h = p := by
    rw [hp, adaptMultiCalAction, balance]
    congr 1
    · funext q
      simp only [adaptMultiCalDir, sum_bins, h1, h2, h3, h4, active, late, hT', tilt, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, one_mul]
      ring
    · simp [defensivePrecision, sum_bins, h1, h2, h3, h4]
  simp only [Has, perfStochState_snoc, hF, h1, h2, h3, h4, tent_zero hpu.1 hpu.2,
    tent_one hpu.1 hpu.2]
  simp [active, late, hT', add_assoc]

/-- Some run of length `T` with group 0 alone ends with nearly cancelling errors `x`, `y`. -/
private def Reach (T : ℕ) (x y : ℚ) : Prop :=
  (∃ h : Fin T → Bool, ∀ T₀, T ≤ T₀ → Has T₀ T h x y 0 0) ∧
    2 ≤ x - y ∧ -1 ≤ x + y ∧ x + y < 1

private theorem Reach.step {T : ℕ} {x y : ℚ} (H : Reach T x y) :
    ∃ x' y', Reach (T + 1) x' y' ∧ x - y ≤ x' - y' ∧
      (0 ≤ x + y → x' + y' ≤ x + y - 1 / 2) ∧
      (x + y < 0 → (x - y + 1) ^ 2 + 1 ≤ (x' - y' + 1) ^ 2) := by
  obtain ⟨⟨h, hh⟩, hM, hs, hs'⟩ := H
  obtain ⟨b, hb⟩ := climb hM hs hs'
  obtain ⟨hpu, h1, h2, h3, h4, h5⟩ := hb _ rfl _ _ rfl rfl
  exact ⟨_, _, ⟨⟨Fin.snoc h b, fun T₀ hT => (hh T₀ (by omega)).early (by omega) b rfl hpu⟩,
    hM.trans h1, h2, h3⟩, h1, h4, h5⟩

/-- At most two rounds make `x + y` negative. -/
private theorem Reach.neg {T : ℕ} {x y : ℚ} (H : Reach T x y) :
    ∃ T' x' y', T' ≤ T + 2 ∧ Reach T' x' y' ∧ x - y ≤ x' - y' ∧ x' + y' < 0 := by
  rcases lt_or_ge (x + y) 0 with h0 | h0
  · exact ⟨T, x, y, by omega, H, le_rfl, h0⟩
  obtain ⟨x₁, y₁, H₁, hM₁, hs₁, -⟩ := H.step
  have := H.2.2.2
  have := hs₁ h0
  rcases lt_or_ge (x₁ + y₁) 0 with h1 | h1
  · exact ⟨T + 1, x₁, y₁, by omega, H₁, hM₁, h1⟩
  obtain ⟨x₂, y₂, H₂, hM₂, hs₂, -⟩ := H₁.step
  have := hs₂ h1
  exact ⟨T + 2, x₂, y₂, le_rfl, H₂, hM₁.trans hM₂, by linarith⟩

/-- With group 0 alone, its errors can be driven apart like the square root of the run length. -/
private theorem exists_reach (N : ℕ) :
    ∃ T x y, T ≤ 3 * N + 2 ∧ Reach T x y ∧ (N : ℚ) ≤ (x - y + 1) ^ 2 := by
  induction N with
  | zero =>
    have h0 : ∀ T₀, Has T₀ 0 Fin.elim0 0 0 0 0 := fun T₀ => by simp [Has, perfStochState]
    have b0 : balance 0 0 (bisectSteps (|0| + |0|)) = 0 := by
      simp [balance, defensiveForecast, tilt]
    have b1 : balance 1 0 (bisectSteps (|1| + |0|)) = 1 := by
      simp [balance, defensiveForecast, tilt, tentWeight, gridPt]
    have h1 : ∀ T₀, 2 ≤ T₀ → Has T₀ 1 (Fin.snoc Fin.elim0 true) 1 0 0 0 := fun T₀ hT => by
      simpa [boolToRat] using (h0 T₀).early (by omega) true b0.symm (by norm_num)
    have h2 : ∀ T₀, 2 ≤ T₀ → Has T₀ 2 (Fin.snoc (Fin.snoc Fin.elim0 true) false) 1 (-1) 0 0 :=
      fun T₀ hT => by
        simpa [boolToRat] using (h1 T₀ hT).early (by omega) false b1.symm (by norm_num)
    exact ⟨2, 1, -1, le_rfl, ⟨⟨_, h2⟩, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  | succ N ih =>
    obtain ⟨T, x, y, hT, H, hN⟩ := ih
    obtain ⟨T₁, x₁, y₁, hT₁, H₁, hM₁, hs₁⟩ := H.neg
    obtain ⟨x₂, y₂, H₂, -, -, hgain⟩ := H₁.step
    refine ⟨T₁ + 1, x₂, y₂, by omega, H₂, ?_⟩
    have := hgain hs₁
    have := H.2.1
    push_cast
    nlinarith

/-- Once group 0's errors are far apart, each of `j` yes answers in a row adds a
fixed amount to both of group 1's errors. -/
private theorem exists_hold {T₀ : ℕ} {h : Fin T₀ → Bool} {x y : ℚ} (H : Has T₀ T₀ h x y 0 0)
    {n : ℕ} (hM : 22 * (n : ℚ) + 30 ≤ x - y) (hs : -1 ≤ x + y) (hs' : x + y < 1) (j : ℕ)
    (hj : j ≤ n) :
    ∃ (h' : Fin (T₀ + j) → Bool) (u v : ℚ), Has T₀ (T₀ + j) h' x y u v ∧
      81 / 400 * j ≤ u ∧ 99 / 400 * j ≤ v ∧ u + v ≤ j := by
  induction j with
  | zero => exact ⟨h, 0, 0, H, by simp, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨h', u, v, H', hu, hv, huv⟩ := ih (by omega)
    have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have hjn : (j : ℚ) ≤ n := by exact_mod_cast (Nat.le_of_succ_le hj)
    obtain ⟨hp, hp'⟩ := hold hM hs hs' (by linarith) (by linarith) (huv.trans hjn)
    refine ⟨Fin.snoc h' true, _, _, H'.both (by omega) true rfl ⟨by linarith, by linarith⟩, ?_⟩
    simp only [boolToRat, ↓reduceIte]
    push_cast
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **A Rare Group Inside a Large One Pays More Than Its Own Count**: group 0 is active at
every round and group 1 only at the last `n`. For every `n` there are yes/no answers after which
the existing forecaster has squared calibration error at least `n ^ 2 / 10` on group 1. The start
`T₀` of group 1 can be taken at most quadratic in `n`.

The error and the count are those of `one_question_miss_le`, where the bound is `3 * n`. For the
reweighted forecaster see `overlap_repaired`. -/
theorem overlap_miss_ge (n : ℕ) :
    ∃ (T₀ : ℕ) (h : Fin (T₀ + n) → Bool), T₀ ≤ 3000 * (n + 1) ^ 2 ∧
      asked (late T₀) 1 (T₀ + n) h = n ∧
      (n : ℚ) ^ 2 / 10 ≤
        ∑ k, miss (late T₀) (perfStochForecast (active (late T₀)) 0) 0 1 k (T₀ + n) h ^ 2 := by
  obtain ⟨T₀, x, y, hT, ⟨⟨h, hh⟩, hM, hs, hs'⟩, hN⟩ := exists_reach ((22 * n + 31) ^ 2)
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hlen : 3 * (22 * n + 31) ^ 2 + 2 ≤ 3000 * (n + 1) ^ 2 := by
    ring_nf
    omega
  have hM' : 22 * (n : ℚ) + 30 ≤ x - y := by
    push_cast at hN
    have := (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).mp hN
    linarith
  obtain ⟨h', u, v, ⟨-, -, h3, h4⟩, hu, hv, -⟩ := exists_hold (hh T₀ le_rfl) hM' hs hs' n le_rfl
  refine ⟨T₀, h', by linarith, by rw [asked_late_one]; omega, ?_⟩
  rw [perfStochState_active] at h3 h4
  rw [Fin.sum_univ_two, h3, h4]
  nlinarith [mul_self_le_mul_self (by positivity) hu, mul_self_le_mul_self (by positivity) hv]

/-- **The Reweighted Forecaster Does Not Fail Here**: for the same two groups and any answers,
group 1 pays at most `4 * n` times the harmonic number of the run length. In `overlap_miss_ge` that
length is at most quadratic in `n`, so this is far below `n ^ 2 / 10`. -/
theorem overlap_repaired (T₀ T : ℕ) (h : Fin T → Bool) :
    ∑ k, miss (late T₀) (ownForecast (fun _ => 1) (late T₀) 0) 0 1 k T h ^ 2 ≤
      4 * asked (late T₀) 1 T h * harmonic T := by
  refine (own_miss_le (fun _ => one_pos) (late T₀) 0 (fun _ _ => Or.inr (Finset.subset_univ _))
    (Finset.mem_univ 1) T h).trans (le_of_eq ?_)
  norm_num
  ring

/-- **No Bound in Terms of the Group's Own Count**: for overlapping groups the existing forecaster
has no bound of the form of `one_question_miss_le`, whatever the constant. Two groups are enough,
with group 0 active at every round and group 1 from some round on. -/
theorem no_overlap_miss_le :
    ¬∃ C : ℚ, ∀ (T₀ T : ℕ) (h : Fin T → Bool),
      ∑ k, miss (late T₀) (perfStochForecast (active (late T₀)) 0) 0 1 k T h ^ 2 ≤
        C * asked (late T₀) 1 T h := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (10 * C) 0)
  obtain ⟨T₀, h, -, hcount, hmiss⟩ := overlap_miss_ge n
  have h1 := hmiss.trans (hC T₀ _ h)
  rw [hcount] at h1
  have hpos : (0 : ℚ) < n := (le_max_right _ _).trans_lt hn
  have := (le_max_left _ _).trans_lt hn
  nlinarith

end Run

end Rati.Values.RareQuestions
