/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Quotes

/-!
# Learning from What Was Thought Impossible

When `B` is observed, Bayes' rule asks that the new price of `A` is the old price of `A ∧ B` over
the old price of `B`. If `B` had the price `0`, this says nothing, and if its price was very low,
hardly anything was at stake in the bets on it. But a bet that is called off unless `B` is true
costs its owner nothing in the other case, so its stake need not shrink with the price of `B`. The
quotes of `Quotes` have a price for `A` given `B` in any case, and here they are compared with what
comes.

* **`Joint.learning_from_surprises`**: when `B` is observed, the new prices do not keep departing in
  any watched direction from those that were quoted given `B`. How likely `B` seemed does not
  appear in the bound. The same is true under any condition that has not been ruled out, so what
  one would learn if the condition were true follows Bayes' rule as well. And under each condition
  the price of a claim moves a bounded amount in total and converges, however unlikely the
  condition is.
* **`surprises_teach`**: the evidence may have a price near `0` on every day.
* **`Joint.any_answer_fits`**: the prices of one day do not say what to believe given a claim with
  the price `0`. Everything is allowed that fits the worlds in which the claim is true.

So a single surprise leaves all freedom. What is excluded is to be wrong after surprises again and
again in a way that somebody could have foreseen.

## What is not covered

* The bound has a constant for each signal, so it says little about surprises that are few.
* What may be observed on a day has to be on a finite list, and is settled at the end of the day.
* The quotes are shown to exist, and are not computed.
-/

namespace Rati.Market

open scoped BigOperators Topology
open Set Filter

/-! ## §1. A list of bettors without end -/

section List

variable {World Φ : Type*} {eval : World → Φ → ℝ} {both : Φ → Φ → Φ} {sure : Φ}

/-- `U` is either true or false in every world. -/
def Sharp (eval : World → Φ → ℝ) (U : Φ) : Prop := ∀ w, eval w U = 0 ∨ eval w U = 1

/-- The strategy that does the same from day `k` on, and holds nothing before. -/
def Bet.since (k : ℕ) (σ : Bet Φ) : Bet Φ := fun t h x => if k ≤ t then σ t h x else 0

theorem Bet.Smooth.since {W : ℕ → Set World} {U : Φ} {σ : Bet Φ}
    (hσ : σ.Smooth eval both W U) (k : ℕ) : (σ.since k).Smooth eval both W U where
  abs_le t h x hx hU v hv := by
    rw [Bet.since]
    split_ifs
    · exact hσ.abs_le t h x hx hU v hv
    · simp
  worth t h v := by
    unfold Bet.since
    split_ifs
    · exact hσ.worth t h v
    · simp only [zero_apply]
      exact continuousOn_const
  cost t h := by
    unfold Bet.since
    split_ifs
    · exact hσ.cost t h
    · simp only [zero_apply]
      exact continuousOn_const

theorem Bet.gain_since (U : Φ) (σ : Bet Φ) (x : ℕ → Quotes Φ) (k t : ℕ) :
    (σ.since k).gain U x t = if k ≤ t then σ.gain U x t else 0 := by
  rw [Bet.gain, Bet.since]
  split_ifs
  exacts [rfl, zero_apply _]

theorem Bet.earned_le_since {U : Φ} {σ : Bet Φ} {x : ℕ → Quotes Φ} {n : ℕ}
    (h1 : ∀ t < n, |σ.gain U x t| ≤ 1) (k : ℕ) :
    σ.earned U x n ≤ k + (σ.since k).earned U x n := by
  have h : ∀ t ∈ Finset.range n,
      σ.gain U x t ≤ (if t < k then 1 else 0) + (σ.since k).gain U x t := fun t ht => by
    rw [Bet.gain_since]
    split_ifs with h2 h3 h3
    · omega
    · rw [add_zero]
      exact (le_abs_self _).trans (h1 t (Finset.mem_range.mp ht))
    · rw [zero_add]
    · omega
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add_left ?_ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card fun t ht => Finset.mem_range.mpr
    (Finset.mem_filter.mp ht).2).trans (Finset.card_range k).le

theorem Bet.turnover_since_le (U : Φ) (σ : Bet Φ) (x : ℕ → Quotes Φ) (k n : ℕ) :
    (σ.since k).turnover U x n ≤ σ.turnover U x n := by
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Bet.gain_since]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Quotes that are safe from all bettors on a list, at every scale. Bettor `j` bets under the
condition `(σ j).1`. -/
noncomputable def listQuotes (eval : World → Φ → ℝ) (both : Φ → Φ → Φ) (W : ℕ → Set World)
    (σ : ℕ → Φ × Bet Φ) : ℕ → Quotes Φ :=
  openQuotes eval both W (watched fun t => Finset.range (t + 1)) (scaleShare listShare) scaleStake
    (fun x : ℕ × ℕ => (σ x.1).1) fun x => (σ x.1).2.since (max x.1 x.2)

/-- **Safe from Every Bettor on a List**: bettor `j` earns little for every scale `k`, as long as
its condition has not been ruled out. The quotes fit what is possible on every day. -/
theorem Joint.listQuotes_spec [Countable Φ] (hJ : Joint eval both sure) {W : ℕ → Set World}
    (hanti : Antitone W) (hne : ∀ t, (W t).Nonempty) {σ : ℕ → Φ × Bet Φ}
    (hU : ∀ j, Sharp eval (σ j).1) (hσ : ∀ j, (σ j).2.Smooth eval both W (σ j).1) :
    (∀ t, listQuotes eval both W σ t ∈ fitting eval both (W t)) ∧
    ∀ j k n : ℕ, (given eval (W n) (σ j).1).Nonempty →
      (σ j).2.earned (σ j).1 (listQuotes eval both W σ) n ≤
        j + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((j + 1) * (j + 2))) +
          1 / 2 ^ (k + 1) * (σ j).2.turnover (σ j).1 (listQuotes eval both W σ) n := by
  have hmono : Monotone fun t => Finset.range (t + 1) := fun _ _ hst =>
    Finset.range_mono (by omega)
  obtain ⟨hfit, h⟩ := hJ.quotes_earned_le hanti hne (watched_mono hmono)
    (share := scaleShare listShare) (η := scaleStake) (U := fun x : ℕ × ℕ => (σ x.1).1)
    (σ := fun x => (σ x.1).2.since (max x.1 x.2)) (scaleShare_pos listShare_pos)
    (sum_scaleShare_le listShare_pos fun t => sum_reciprocal_le (t + 1)) scaleStake_mem
    (fun x => hU x.1) (fun x => (hσ x.1).since _) fun t x hx h y => ite_eq_right fun hle => hx
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
  refine ⟨hfit, fun j k n hn => ?_⟩
  change ∀ t, listQuotes eval both W σ t ∈ fitting eval both (W t) at hfit
  have h1 := h (j, k) _ (mem_watched hmono (Finset.self_mem_range_succ j) k) n hn
  rw [scale_cost, listShare, div_div_eq_mul_div, div_one] at h1
  have h2 := (σ j).2.earned_le_since (hJ.abs_gain_le hanti (hσ j) hfit hn) (max j k)
  have h3 := mul_le_mul_of_nonneg_left ((σ j).2.turnover_since_le (σ j).1
    (listQuotes eval both W σ) (max j k) n) (scaleStake_mem (j, k)).1.le
  have h4 : scaleStake (j, k) = 1 / 2 ^ (k + 1) := rfl
  have h5 : ((max j k : ℕ) : ℝ) ≤ j + k := by exact_mod_cast max_le (by omega) (by omega)
  change ((σ j).2.since (max j k)).earned (σ j).1 (listQuotes eval both W σ) n ≤
    _ + scaleStake (j, k) *
      ((σ j).2.since (max j k)).turnover (σ j).1 (listQuotes eval both W σ) n at h1
  rw [h4] at h1 h3
  linarith

/-- Do with the price of `A` given `U` what the plan does with its only question. -/
def ask (U A : Φ) (π : Plan) : Φ × Bet Φ :=
  (U, fun t h x => π t (fun s => (h s U A, none)) (x U A) • .proj A)

theorem ask_gain (U A : Φ) (π : Plan) (x : ℕ → Quotes Φ) (t : ℕ) :
    (ask U A π).2.gain U x t = gain (on (.proj A) π) (fun t => x t U) t := rfl

theorem Joint.ask_smooth (hJ : Joint eval both sure) (W : ℕ → Set World) (U A : Φ) {π : Plan}
    (hπ : π.Smooth) : (ask U A π).2.Smooth eval both W U where
  abs_le t h x hx hU v hv := (on_smooth (isClaim_proj hJ.mem A) hπ).abs_le t (fun s => h s U) _
    (hJ.fitting_outlook hx hU) _ hv
  worth t h v := by
    have h1 : ContinuousOn (fun x : Quotes Φ => π t (fun s => (h s U A, none)) (x U A)) box :=
      (hπ.continuous t _).comp (continuous_apply_apply U A).continuousOn fun _ hx => hx U A
    exact h1.fun_mul continuousOn_const
  cost t h := by
    have h1 : ContinuousOn (fun x : Quotes Φ => π t (fun s => (h s U A, none)) (x U A)) box :=
      (hπ.continuous t _).comp (continuous_apply_apply U A).continuousOn fun _ hx => hx U A
    exact h1.fun_mul (continuous_apply_apply U A).continuousOn

end List

/-! ## §2. Learning from what is observed -/

section Lessons

variable {World Φ : Type*} {eval : World → Φ → ℝ} {both : Φ → Φ → Φ} {sure : Φ}

/-- What a signal claims to foresee. At the end of day `t` one of `options t` may be observed. If it
is `B`, the price of `claim t B` will change. The signal says how much to bet that it will be above
the price that was quoted for `claim t B` given `B`. All this may be done under a condition `unit`,
as if it were already known to be true. -/
structure Lesson (Φ : Type*) where
  unit : Φ
  options : ℕ → Finset Φ
  claim : ℕ → Φ → Φ
  signal : (t : ℕ) → (Fin t → Quotes Φ) → Quotes Φ → Φ → ℝ

/-- The condition is true or false, at most one of the options of a day is true, and the signal is
continuous with values between `-1` and `1`. -/
structure Lesson.Fair (eval : World → Φ → ℝ) (L : Lesson Φ) : Prop where
  sharp : Sharp eval L.unit
  exclusive : ∀ t w, ∀ B ∈ L.options t, ∀ B' ∈ L.options t, B ≠ B' → eval w B * eval w B' = 0
  abs_le : ∀ t h x B, |L.signal t h x B| ≤ 1
  continuous : ∀ t h B, ContinuousOn (fun x => L.signal t h x B) box

/-- Bet on all options of a day at once. The bet on `B` is called off unless `B` is observed. -/
def Lesson.bet (both : Φ → Φ → Φ) (L : Lesson Φ) : Bet Φ := fun t h x =>
  ∑ B ∈ L.options t, L.signal t h x B •
    (.proj (both (L.claim t B) B) - x (both B L.unit) (L.claim t B) • .proj B)

theorem Lesson.bet_apply (L : Lesson Φ) (t : ℕ) (h : Fin t → Quotes Φ) (x : Quotes Φ) (v : Φ → ℝ) :
    L.bet both t h x v = ∑ B ∈ L.options t, L.signal t h x B *
      (v (both (L.claim t B) B) - x (both B L.unit) (L.claim t B) * v B) := by
  simp only [Lesson.bet, FunLike.coe_sum, Finset.sum_apply, smul_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

variable {L : Lesson Φ} {W : ℕ → Set World}

/-- At today's quotes the bet is worth nothing. -/
theorem Joint.lesson_cost (hJ : Joint eval both sure) (L : Lesson Φ) {V : Set World} {x : Quotes Φ}
    (hx : x ∈ fitting eval both V) (t : ℕ) (h : Fin t → Quotes Φ) :
    L.bet both t h x (x L.unit) = 0 := by
  rw [Lesson.bet_apply]
  exact Finset.sum_eq_zero fun B _ => by rw [hJ.fitting_chain hx, sub_self, mul_zero]

theorem Joint.lesson_world_le (hJ : Joint eval both sure) (hL : L.Fair eval) {x : Quotes Φ}
    (hx : ∀ U A, x U A ∈ Icc (0 : ℝ) 1) (t : ℕ) (h : Fin t → Quotes Φ) (w : World) :
    |L.bet both t h x (eval w)| ≤ 1 := by
  rw [Lesson.bet_apply]
  by_cases hB : ∃ B ∈ L.options t, eval w B ≠ 0
  · obtain ⟨B, hmem, hB⟩ := hB
    rw [Finset.sum_eq_single_of_mem B hmem fun B' hmem' hne => ?_]
    · have h1 : eval w (both (L.claim t B) B) - x (both B L.unit) (L.claim t B) * eval w B =
          (eval w (L.claim t B) - x (both B L.unit) (L.claim t B)) * eval w B := by
        rw [hJ.both]
        ring
      obtain ⟨a0, a1⟩ := hJ.mem w (L.claim t B)
      obtain ⟨c0, c1⟩ := hx (both B L.unit) (L.claim t B)
      obtain ⟨b0, b1⟩ := hJ.mem w B
      rw [h1]
      refine abs_mul_le_one (hL.abs_le t h x B) (abs_mul_le_one ?_ ?_)
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, b1⟩
    · have h1 : eval w B' = 0 :=
        (mul_eq_zero.mp (hL.exclusive t w B' hmem' B hmem hne)).resolve_right hB
      rw [hJ.both, h1]
      ring
  · push Not at hB
    rw [Finset.sum_eq_zero fun B hmem => by rw [hJ.both, hB B hmem]; ring, abs_zero]
    exact zero_le_one

theorem Joint.lesson_smooth (hJ : Joint eval both sure) (hL : L.Fair eval) (W : ℕ → Set World) :
    (L.bet both).Smooth eval both W L.unit where
  abs_le t h x hx _ v hv := by
    rw [map_sub, hJ.lesson_cost L hx, sub_zero]
    have h1 := fun w => abs_le.mp (hJ.lesson_world_le hL (hJ.fitting_mem hx) t h w)
    refine abs_le.mpr ⟨?_, price_le_of_worlds (fun w _ => (h1 w).2) hv⟩
    have h2 := price_le_of_worlds (c := -L.bet both t h x) (r := 1)
      (fun w _ => neg_le.mp (h1 w).1) hv
    exact neg_le.mp h2
  worth t h v := by
    simp only [Lesson.bet_apply]
    exact continuousOn_finsetSum _ fun B _ => (hL.continuous t h B).fun_mul
      (continuousOn_const.sub
        ((continuous_apply_apply _ _).continuousOn.fun_mul continuousOn_const))
  cost t h := by
    simp only [Lesson.bet_apply]
    exact continuousOn_finsetSum _ fun B _ => (hL.continuous t h B).fun_mul
      ((continuous_apply_apply _ _).continuousOn.fun_sub
        ((continuous_apply_apply _ _).continuousOn.fun_mul
          (continuous_apply_apply _ _).continuousOn))

/-- `seen t` is what has been observed at the end of day `t`. If this is nothing, then all options
of the day have turned out false. -/
structure Observed (eval : World → Φ → ℝ) (W : ℕ → Set World) (options : ℕ → Finset Φ)
    (seen : ℕ → Option Φ) : Prop where
  some : ∀ t, ∀ B ∈ seen t, B ∈ options t ∧ ∀ w ∈ W (t + 1), eval w B = 1
  none : ∀ t, seen t = Option.none → ∀ B ∈ options t, ∀ w ∈ W (t + 1), eval w B = 0

/-- How far the new price of the claim lies above the one that was quoted for the case that this is
observed, times the signal. By Bayes' rule it would be `0`. -/
def Lesson.missed (both : Φ → Φ → Φ) (L : Lesson Φ) (seen : ℕ → Option Φ) (x : ℕ → Quotes Φ)
    (t : ℕ) : ℝ :=
  (seen t).elim 0 fun B => L.signal t (fun s => x s) (x t) B *
    (x (t + 1) L.unit (L.claim t B) - x t (both B L.unit) (L.claim t B))

/-- Without a condition, the new price of the claim is compared with its old price given `B`. -/
theorem Joint.missed_of_sure (hJ : Joint eval both sure) (hL : L.unit = sure) {x : ℕ → Quotes Φ}
    (hx : ∀ t, x t ∈ fitting eval both (W t)) {seen : ℕ → Option Φ} {t : ℕ} {B : Φ}
    (hB : seen t = some B) : L.missed both seen x t = L.signal t (fun s => x s) (x t) B *
      (x (t + 1) sure (L.claim t B) - x t B (L.claim t B)) := by
  rw [Lesson.missed, hB, Option.elim_some, hL,
    hJ.fitting_congr (hx t) (U := both B sure) (V := B) fun w _ => by
      rw [hJ.both, hJ.sure, mul_one]]

/-- The number of days before `n` on which something has been observed. -/
def lessons (seen : ℕ → Option Φ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t => (seen t).isSome).card

/-- What the bet gains is what Bayes' rule has missed. The price of what is observed does not
appear. -/
theorem Joint.lesson_gain (hJ : Joint eval both sure) (hL : L.Fair eval) {x : ℕ → Quotes Φ}
    (hx : ∀ t, x t ∈ fitting eval both (W t)) {seen : ℕ → Option Φ}
    (hseen : Observed eval W L.options seen) {t : ℕ}
    (ht : (given eval (W (t + 1)) L.unit).Nonempty) :
    (L.bet both).gain L.unit x t = L.missed both seen x t := by
  rw [Bet.gain, map_sub, hJ.lesson_cost L (hx t), sub_zero, Lesson.bet_apply]
  have hv := hJ.fitting_outlook (hx (t + 1)) ht
  have hzero : ∀ B, (∀ w ∈ W (t + 1), eval w B = 0) →
      L.signal t (fun s => x s) (x t) B * (x (t + 1) L.unit (both (L.claim t B) B) -
        x t (both B L.unit) (L.claim t B) * x (t + 1) L.unit B) = 0 := fun B hB => by
    have h1 : x (t + 1) L.unit B = 0 :=
      price_eq_of_worlds (c := .proj B) (W := given eval (W (t + 1)) L.unit)
        (fun w hw => hB w hw.1) hv
    rw [h1, hJ.both_eq_zero _ hv h1]
    ring
  rw [Lesson.missed]
  cases hs : seen t with
  | none => exact Finset.sum_eq_zero fun B hB => hzero B (hseen.none t hs B hB)
  | some B =>
    obtain ⟨hmem, hB⟩ := hseen.some t B hs
    rw [Finset.sum_eq_single_of_mem B hmem fun B' hmem' hne => hzero B' fun w hw => by
      have h1 := hL.exclusive t w B' hmem' B hmem hne
      rwa [hB w hw, mul_one] at h1]
    have h1 : x (t + 1) L.unit B = 1 :=
      price_eq_of_worlds (c := .proj B) (W := given eval (W (t + 1)) L.unit)
        (fun w hw => hB w hw.1) hv
    have h2 : x (t + 1) L.unit (both (L.claim t B) B) = x (t + 1) L.unit (L.claim t B) :=
      price_congr (fun w hw => by rw [hJ.both, hB w hw.1, mul_one]) hv
    rw [h1, h2, mul_one]
    rfl

theorem Joint.lesson_earned (hJ : Joint eval both sure) (hL : L.Fair eval) (hanti : Antitone W)
    {x : ℕ → Quotes Φ} (hx : ∀ t, x t ∈ fitting eval both (W t)) {seen : ℕ → Option Φ}
    (hseen : Observed eval W L.options seen) {n : ℕ} (hn : (given eval (W n) L.unit).Nonempty) :
    (L.bet both).earned L.unit x n = ∑ t ∈ Finset.range n, L.missed both seen x t ∧
      (L.bet both).turnover L.unit x n ≤ lessons seen n := by
  have hpos : ∀ t ∈ Finset.range n, (given eval (W (t + 1)) L.unit).Nonempty := fun t ht =>
    hn.mono (given_mono eval (hanti (Finset.mem_range.mp ht)) L.unit)
  have hgain := fun t ht => hJ.lesson_gain hL hx hseen (hpos t ht)
  refine ⟨Finset.sum_congr rfl hgain, ?_⟩
  have h1 : ∀ t ∈ Finset.range n, (L.bet both).gain L.unit x t ^ 2 ≤
      if (seen t).isSome then 1 else 0 := fun t ht => by
    split_ifs with hs
    · exact (sq_le_one_iff_abs_le_one _).mpr
        (hJ.abs_gain_le hanti (hJ.lesson_smooth hL W) hx hn t (Finset.mem_range.mp ht))
    · rw [hgain t ht, Lesson.missed, Option.not_isSome_iff_eq_none.mp hs, Option.elim_none,
        zero_pow two_ne_zero]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, lessons]

/-- The same signal, betting the other way round. -/
def Lesson.flip (L : Lesson Φ) : Lesson Φ := { L with signal := fun t h x B => -L.signal t h x B }

theorem Lesson.Fair.flip (hL : L.Fair eval) : L.flip.Fair eval where
  sharp := hL.sharp
  exclusive := hL.exclusive
  abs_le t h x B := (abs_neg _).trans_le (hL.abs_le t h x B)
  continuous t h B := (hL.continuous t h B).neg

theorem Lesson.missed_flip (both : Φ → Φ → Φ) (L : Lesson Φ) (seen : ℕ → Option Φ)
    (x : ℕ → Quotes Φ) (t : ℕ) : L.flip.missed both seen x t = -L.missed both seen x t := by
  rw [Lesson.missed, Lesson.missed]
  cases seen t with
  | none => exact neg_zero.symm
  | some B => exact neg_mul _ _

/-- Every signal in both directions. -/
def sided (L : ℕ → Lesson Φ) (m : ℕ) : Lesson Φ :=
  if m % 2 = 0 then L (m / 2) else (L (m / 2)).flip

/-- One list for everything that is watched: every signal in both directions, and for every pair on
the list, of a condition and a claim, leaning against the price of the claim given the condition,
and buying low and selling high at all rational levels. -/
noncomputable def learners (both : Φ → Φ → Φ) (pairs : ℕ → Φ × Φ) (L : ℕ → Lesson Φ) (n : ℕ) :
    Φ × Bet Φ :=
  if n % 3 = 0 then ((sided L (n / 3)).unit, (sided L (n / 3)).bet both)
  else if n % 3 = 1 then ask (pairs (n / 3)).1 (pairs (n / 3)).2 lean
  else
    let y := (Denumerable.eqv (ℕ × ℚ × ℚ)).symm (n / 3)
    ask (pairs y.1).1 (pairs y.1).2 (swing y.2.1 y.2.2)

/-- Quotes for a list of pairs of a condition and a claim, and for a list of signals. -/
noncomputable def learnQuotes (eval : World → Φ → ℝ) (both : Φ → Φ → Φ) (W : ℕ → Set World)
    (pairs : ℕ → Φ × Φ) (L : ℕ → Lesson Φ) : ℕ → Quotes Φ :=
  listQuotes eval both W (learners both pairs L)

/-- **Nobody Has to Know the Future**: the quotes of day `t` depend only on the worlds that are left
on the days up to `t`. -/
theorem learnQuotes_congr {W W' : ℕ → Set World} {pairs : ℕ → Φ × Φ} {L : ℕ → Lesson Φ} {t : ℕ}
    (h : ∀ s ≤ t, W s = W' s) :
    learnQuotes eval both W pairs L t = learnQuotes eval both W' pairs L t := openQuotes_congr h

/-- **Learning from Surprises**: let pairs of a condition and a claim be listed, and let signals be
listed that claim to foresee how prices will depart from Bayes' rule. Whatever is learned, the
quotes `learnQuotes` have these properties.

* On every day they fit what is still possible.
* As long as the condition of pair `i` has not been ruled out, all squared changes of the price of
  its claim, given the condition, add up to at most a constant that depends only on `i`. If the
  condition is never ruled out, this price converges.
* When `B` is observed, new prices are compared with the prices that were quoted given `B`. The
  differences in the direction of signal `j` add up to at most a constant plus `1 / 2 ^ (k + 1)` for
  each observation, for every `k`.

How likely a condition or an observation seemed does not matter in any of this. -/
theorem Joint.learning_from_surprises [Countable Φ] (hJ : Joint eval both sure)
    (hanti : Antitone W) (hne : ∀ t, (W t).Nonempty) {pairs : ℕ → Φ × Φ}
    (hpairs : ∀ i, Sharp eval (pairs i).1) {L : ℕ → Lesson Φ} (hL : ∀ j, (L j).Fair eval) :
    (∀ t, learnQuotes eval both W pairs L t ∈ fitting eval both (W t)) ∧
    (∀ i n : ℕ, (given eval (W n) (pairs i).1).Nonempty →
      ∑ t ∈ Finset.range n, (learnQuotes eval both W pairs L (t + 1) (pairs i).1 (pairs i).2 -
        learnQuotes eval both W pairs L t (pairs i).1 (pairs i).2) ^ 2 ≤
      6 * i + 5 / 2 + 4 * Real.log (2 * ((3 * i + 2) * (3 * i + 3)))) ∧
    (∀ i, (∀ n, (given eval (W n) (pairs i).1).Nonempty) → ∃ r, Tendsto
      (fun t => learnQuotes eval both W pairs L t (pairs i).1 (pairs i).2) atTop (𝓝 r)) ∧
    ∀ j seen, Observed eval W (L j).options seen → ∀ k n : ℕ,
      (given eval (W n) (L j).unit).Nonempty →
      |∑ t ∈ Finset.range n, (L j).missed both seen (learnQuotes eval both W pairs L) t| ≤
        6 * j + 3 + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((6 * j + 4) * (6 * j + 5))) +
          1 / 2 ^ (k + 1) * lessons seen n := by
  have hside : ∀ m, (sided L m).Fair eval := fun m => by
    rw [sided]
    split_ifs
    exacts [hL _, (hL _).flip]
  obtain ⟨hfit, h⟩ := hJ.listQuotes_spec hanti hne (σ := learners both pairs L)
    (fun n => by
      rw [learners]
      split_ifs
      exacts [(hside _).sharp, hpairs _, hpairs _])
    (fun n => by
      rw [learners]
      split_ifs
      exacts [hJ.lesson_smooth (hside _) W, hJ.ask_smooth W _ _ lean_smooth,
        hJ.ask_smooth W _ _ (swing_smooth _ _)])
  change ∀ t, learnQuotes eval both W pairs L t ∈ fitting eval both (W t) at hfit
  change ∀ j k n : ℕ, _ → (learners both pairs L j).2.earned _ (learnQuotes eval both W pairs L) n ≤
    _ + _ * (learners both pairs L j).2.turnover _ (learnQuotes eval both W pairs L) n at h
  set x := learnQuotes eval both W pairs L with hx
  have hunit : ∀ U A t, x t U A ∈ Icc (0 : ℝ) 1 := fun U A t => hJ.fitting_mem (hfit t) U A
  have hlean : ∀ i, learners both pairs L (3 * i + 1) = ask (pairs i).1 (pairs i).2 lean :=
    fun i => by
      rw [learners, ite_eq_right (by omega), ite_eq_left (by omega),
        show (3 * i + 1) / 3 = i by omega]
  have hswing : ∀ i (a b : ℚ), learners both pairs L (3 * Denumerable.eqv _ (i, a, b) + 2) =
      ask (pairs i).1 (pairs i).2 (swing a b) := fun i a b => by
    rw [learners, ite_eq_right (by omega), ite_eq_right (by omega),
      show (3 * Denumerable.eqv _ (i, a, b) + 2) / 3 = Denumerable.eqv _ (i, a, b) by omega]
    simp only [Equiv.symm_apply_apply]
  have hmoved : ∀ i n : ℕ, (given eval (W n) (pairs i).1).Nonempty →
      moved (.proj (pairs i).2) (fun t => x t (pairs i).1) n ≤
        6 * i + 5 / 2 + 4 * Real.log (2 * ((3 * i + 2) * (3 * i + 3))) := fun i n hn => by
    have h1 := h (3 * i + 1) 0 n
    rw [hlean] at h1
    have h2 : earned (on (.proj (pairs i).2) lean) (fun t => x t (pairs i).1) n ≤
        (3 * i + 1 + 2 * Real.log (2 * ((3 * i + 2) * (3 * i + 3)))) +
          1 / 2 * turnover (on (.proj (pairs i).2) lean) (fun t => x t (pairs i).1) n := by
      refine (h1 hn).trans (le_of_eq ?_)
      push_cast
      ring_nf
      rfl
    exact (claim_movement_le (hunit _ _) h2).trans (le_of_eq (by ring))
  refine ⟨hfit, hmoved, fun i hn => claim_converges (c := .proj (pairs i).2)
    (P := fun t => x t (pairs i).1) (hunit _ _) fun a b => ?_, fun j seen hseen k n hn => ?_⟩
  · have h1 := fun n => h (3 * Denumerable.eqv _ (i, a, b) + 2) 0 n
    rw [hswing] at h1
    exact ⟨_, fun n => (h1 n (hn n)).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      ((turnover_on_le (hunit _ _) (swing_smooth _ _) n).trans (hmoved i n (hn n)))
        (by positivity)) _)⟩
  have hbound : ∀ m : ℕ, m ≤ 2 * j + 1 → ∀ l : Lesson Φ, l.Fair eval → l.unit = (L j).unit →
      l.options = (L j).options → sided L m = l →
      ∑ t ∈ Finset.range n, l.missed both seen x t ≤
        6 * j + 3 + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((6 * j + 4) * (6 * j + 5))) +
          1 / 2 ^ (k + 1) * lessons seen n := fun m hm l hl hu ho heq => by
    rw [← ho] at hseen
    rw [← hu] at hn
    obtain ⟨h1, h2⟩ := hJ.lesson_earned hl hanti hfit hseen hn
    have h3 := h (3 * m) k n
    rw [learners, ite_eq_left (by omega), Nat.mul_div_cancel_left _ three_pos, heq] at h3
    have h3 := h3 hn
    simp only at h3
    rw [h1] at h3
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (k + 1))
    have h5 : (m : ℝ) ≤ 2 * j + 1 := by exact_mod_cast hm
    have h6 : Real.log ((k + 1) * (k + 2) * ((3 * m + 1) * (3 * m + 2))) ≤
        Real.log ((k + 1) * (k + 2) * ((6 * j + 4) * (6 * j + 5))) := by
      refine Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    linarith
  refine abs_le.mpr ⟨?_, hbound (2 * j) (by omega) (L j) (hL j) rfl rfl ?_⟩
  · have h1 := hbound (2 * j + 1) le_rfl (L j).flip (hL j).flip rfl rfl (by
      rw [sided, ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega])
    simp only [Lesson.missed_flip, Finset.sum_neg_distrib] at h1
    linarith
  · rw [sided, ite_eq_left (by omega), Nat.mul_div_cancel_left j two_pos]

end Lessons

/-! ## §3. One surprise allows any answer -/

section Freedom

variable {World Φ : Type*} {eval : World → Φ → ℝ} {both : Φ → Φ → Φ} {sure : Φ} {W : Set World}

/-- **One Surprise Allows Any Answer**: let `p` be prices that fit the worlds in `W`, with the price
`0` for a claim `B` that is still possible. Then all prices `y` that fit the worlds in which `B` is
true are prices given `B` for some quotes with the prices `p`. So the prices of one day do not tell
what to believe if `B` is observed, although it may happen. -/
theorem Joint.any_answer_fits [Countable Φ] (hJ : Joint eval both sure) {p y : Φ → ℝ} {B : Φ}
    (hB : Sharp eval B) (hp : p ∈ outlook eval W) (hpB : p B = 0)
    (hy : y ∈ outlook eval (given eval W B)) :
    ∃ x ∈ fitting eval both W, x sure = p ∧ x B = y := by
  have hyW : y ∈ outlook eval W := outlook_mono eval (sep_subset _ _) hy
  have hne : W.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, outlook, image_empty] at hp
    exact closedConvexHull_min (empty_subset _) convex_empty isClosed_empty hp
  obtain ⟨u, hu, hau⟩ := exists_alive hJ.mem hne
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hε : ∀ n, 0 < ε n ∧ ε n ≤ 1 / 2 := fun n =>
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])⟩
  -- Mostly `p`, a little `y`, and very little of everything.
  let q : ℕ → Φ → ℝ := fun n => (1 - ε n) • p + ε n • ((1 - ε n) • y + ε n • u)
  have hq : ∀ n, q n ∈ outlook eval W ∩ alive eval W := fun n => by
    obtain ⟨h0, h1⟩ := hε n
    refine ⟨outlook_convex hp (outlook_convex hyW hu (by linarith) h0.le (by ring))
      (by linarith) h0.le (by ring), fun U hU => ?_⟩
    have h2 := (outlook_mem hJ.mem hp U).1
    have h3 := (outlook_mem hJ.mem hyW U).1
    have h4 := hau U hU
    have h5 : 0 ≤ 1 - ε n := by linarith
    change 0 < (1 - ε n) * p U + ε n * ((1 - ε n) * y U + ε n * u U)
    have := mul_pos h0 (mul_pos h0 h4)
    have := mul_nonneg h0.le (mul_nonneg h5 h3)
    have := mul_nonneg h5 h2
    linarith
  have hbox : ∀ n, ratio both (q n) ∈ box := fun n U A => hJ.ratio_mem (hq n).1 U A
  obtain ⟨x, -, hx⟩ := isCompact_box.ultrafilter_le_nhds'
    ((hyperfilter ℕ).map fun n => ratio both (q n))
    (Ultrafilter.mem_map.mpr (Filter.univ_mem' hbox))
  have hlim : Tendsto (fun n => ratio both (q n)) (hyperfilter ℕ) (𝓝 x) := hx
  have hε0 : Tendsto ε (hyperfilter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (h1.inv_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop).congr fun n =>
      (one_div _).symm
  have hyB : y B = 1 := price_eq_of_worlds (c := .proj B) (W := given eval W B)
    (fun w hw => (hB w).resolve_left hw.2.ne') hy
  refine ⟨x, mem_closure_of_tendsto hlim (.of_forall fun n => ⟨q n, hq n, rfl⟩),
    funext fun A => ?_, funext fun A => ?_⟩
  · have h1 : ∀ n, ratio both (q n) sure A = q n A := fun n => by
      have h2 : q n sure = 1 := price_eq_of_worlds (c := .proj sure) (fun w _ => hJ.sure w) (hq n).1
      rw [ratio, h2, div_one]
      exact price_congr (fun w _ => by rw [hJ.both, hJ.sure, mul_one]) (hq n).1
    have h2 : Tendsto (fun n => ratio both (q n) sure A) (hyperfilter ℕ) (𝓝 (x sure A)) :=
      ((continuous_apply_apply sure A).tendsto x).comp hlim
    simp only [h1] at h2
    refine tendsto_nhds_unique h2 ?_
    have h3 := ((hε0.const_sub 1).mul_const (p A)).add
      (hε0.mul (((hε0.const_sub 1).mul_const (y A)).add (hε0.mul_const (u A))))
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h3
    exact h3
  · have h1 : ∀ n, ratio both (q n) B A = ((1 - ε n) * y A + ε n * u (both A B)) /
        ((1 - ε n) + ε n * u B) := fun n => by
      have h2 : y (both A B) = y A := price_congr (W := given eval W B) (fun w hw => by
        rw [hJ.both, (hB w).resolve_left hw.2.ne', mul_one]) hy
      have h3 : q n (both A B) = ε n * ((1 - ε n) * y A + ε n * u (both A B)) := by
        change (1 - ε n) * p (both A B) + ε n * ((1 - ε n) * y (both A B) + _) = _
        rw [hJ.both_eq_zero A hp hpB, h2, mul_zero, zero_add]
        rfl
      have h4 : q n B = ε n * ((1 - ε n) + ε n * u B) := by
        change (1 - ε n) * p B + ε n * ((1 - ε n) * y B + _) = _
        rw [hpB, hyB, mul_zero, zero_add, mul_one]
        rfl
      rw [ratio, h3, h4, mul_div_mul_left _ _ (hε n).1.ne']
    have h2 : Tendsto (fun n => ratio both (q n) B A) (hyperfilter ℕ) (𝓝 (x B A)) :=
      ((continuous_apply_apply B A).tendsto x).comp hlim
    simp only [h1] at h2
    refine tendsto_nhds_unique h2 ?_
    have h3 := (((hε0.const_sub 1).mul_const (y A)).add (hε0.mul_const (u (both A B)))).div
      ((hε0.const_sub 1).add (hε0.mul_const (u B))) (by simp)
    simp only [sub_zero, one_mul, zero_mul, add_zero, div_one] at h3
    exact h3

end Freedom

/-! ## §4. A surprise every day

On each day a number is drawn and shown. Claims say of finitely many days which numbers they
show. -/

section Numbers

/-- The value of the claim that day `d` shows the number `m`, for all `(d, m)` in `F`. -/
def agrees (w : ℕ → ℕ) (F : Finset (ℕ × ℕ)) : ℝ := if ∀ p ∈ F, w p.1 = p.2 then 1 else 0

/-- The worlds that agree with the numbers shown before day `t`. -/
def shown (ω : ℕ → ℕ) (t : ℕ) : Set (ℕ → ℕ) := {w | ∀ i < t, w i = ω i}

theorem agrees_sharp (F : Finset (ℕ × ℕ)) : Sharp agrees F := fun w => by
  unfold agrees
  split_ifs <;> simp

theorem agrees_joint : Joint agrees (· ∪ ·) ∅ where
  mem w F := by
    unfold agrees
    split_ifs <;> simp
  both w A B := by
    simp only [agrees, Finset.mem_union, or_imp, forall_and, ite_and]
    split_ifs <;> simp
  sure w := by simp [agrees]

theorem agrees_single (w : ℕ → ℕ) (t m : ℕ) : agrees w {(t, m)} = if w t = m then 1 else 0 := by
  simp [agrees]

/-- The claims about day `t` that it shows a certain number below `N`. -/
def numbers (N : ℕ → ℕ) (t : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range (N t)).image fun m => {(t, m)}

/-- A signal for each number that may be shown. -/
def numberLesson (N : ℕ → ℕ) (claim : ℕ → Finset (ℕ × ℕ) → Finset (ℕ × ℕ))
    (signal : (t : ℕ) → (Fin t → Quotes (Finset (ℕ × ℕ))) → Quotes (Finset (ℕ × ℕ)) →
      Finset (ℕ × ℕ) → ℝ) : Lesson (Finset (ℕ × ℕ)) := ⟨∅, numbers N, claim, signal⟩

variable {N : ℕ → ℕ} {ω : ℕ → ℕ}

theorem numbers_observed (hω : ∀ t, ω t < N t) :
    Observed agrees (shown ω) (numbers N) fun t => some {(t, ω t)} where
  some t B hB := by
    obtain rfl := Option.some.inj hB
    refine ⟨Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (hω t), rfl⟩, fun w hw => ?_⟩
    rw [agrees_single, ite_eq_left (hw t t.lt_succ_self)]
  none t h := absurd h (by simp)

theorem given_shown (ω : ℕ → ℕ) (t : ℕ) : (given agrees (shown ω t) ∅).Nonempty :=
  ⟨ω, fun _ _ => rfl, by rw [agrees_joint.sure]; exact one_pos⟩

/-- One of `N` numbers has at most the price `1 / N`. -/
theorem exists_unlikely (hN : ∀ t, 0 < N t) {t : ℕ} {y : Quotes (Finset (ℕ × ℕ))}
    (hy : y ∈ fitting agrees (· ∪ ·) (shown ω t)) : ∃ m < N t, y ∅ {(t, m)} ≤ 1 / N t := by
  have hsum : ∑ m ∈ Finset.range (N t), y ∅ {(t, m)} ≤
      ∑ _m ∈ Finset.range (N t), 1 / (N t : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (hN t).ne')]
    have h2 := price_le_of_worlds (c := ∑ m ∈ Finset.range (N t), .proj {(t, m)}) (r := 1)
      (fun w _ => ?_) (agrees_joint.fitting_outlook hy (given_shown ω t))
    · simp only [FunLike.coe_sum, Finset.sum_apply] at h2
      exact h2
    · simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
        agrees_single, Finset.sum_ite_eq]
      split_ifs
      exacts [le_rfl, zero_le_one]
  obtain ⟨m, hm, hle⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr (hN t).ne') hsum
  exact ⟨m, Finset.mem_range.mp hm, hle⟩

/-- **A Surprise Every Day**: let each day show one of `N t` numbers, and let claims and signals be
given. There are quotes and numbers `ω` such that the evidence of every day `t` has at most the
price `1 / N t`, which may shrink as fast as one likes. Still the prices learn from this evidence by
Bayes' rule on average, in the direction of every signal. -/
theorem surprises_teach (hN : ∀ t, 0 < N t)
    (claim : ℕ → ℕ → Finset (ℕ × ℕ) → Finset (ℕ × ℕ))
    {signal : ℕ → (t : ℕ) → (Fin t → Quotes (Finset (ℕ × ℕ))) → Quotes (Finset (ℕ × ℕ)) →
      Finset (ℕ × ℕ) → ℝ} (h1 : ∀ j t h x B, |signal j t h x B| ≤ 1)
    (hcont : ∀ j t h B, ContinuousOn (fun x => signal j t h x B) box) :
    ∃ (ω : ℕ → ℕ) (x : ℕ → Quotes (Finset (ℕ × ℕ))),
      (∀ t, x t ∈ fitting agrees (· ∪ ·) (shown ω t)) ∧
      (∀ t, x t ∅ {(t, ω t)} ≤ 1 / N t) ∧
      ∀ j k n : ℕ, |∑ t ∈ Finset.range n, signal j t (fun s => x s) (x t) {(t, ω t)} *
        (x (t + 1) ∅ (claim j t {(t, ω t)}) - x t {(t, ω t)} (claim j t {(t, ω t)}))| ≤
        6 * j + 3 + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((6 * j + 4) * (6 * j + 5))) +
          1 / 2 ^ (k + 1) * n := by
  have hL : ∀ j, (numberLesson N (claim j) (signal j)).Fair agrees := fun j => by
    refine ⟨agrees_sharp _, fun t w B hB B' hB' hne => ?_, h1 j, hcont j⟩
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨m', -, rfl⟩ := Finset.mem_image.mp hB'
    rw [agrees_single, agrees_single]
    split_ifs with h h'
    · exact absurd (by rw [← h, ← h']) hne
    all_goals simp
  obtain ⟨x, hx⟩ : ∃ x : (ℕ → ℕ) → ℕ → Quotes (Finset (ℕ × ℕ)), x = fun ω =>
      learnQuotes agrees (· ∪ ·) (shown ω) (fun _ => (∅, ∅))
        fun j => numberLesson N (claim j) (signal j) := ⟨_, rfl⟩
  have hspec := fun ω => agrees_joint.learning_from_surprises (W := shown ω)
    (fun _ _ hst w hw i hi => hw i (hi.trans_le hst)) (fun _ => ⟨ω, fun _ _ => rfl⟩)
    (pairs := fun _ => (∅, ∅)) (fun _ => agrees_sharp _) hL
  have hfit : ∀ ω t, x ω t ∈ fitting agrees (· ∪ ·) (shown ω t) := fun ω => by
    rw [hx]
    exact (hspec ω).1
  -- After looking at the quotes, choose the number with the lowest price.
  let past : (t : ℕ) → (Fin t → ℕ) → ℕ → ℕ := fun t h s => if hs : s < t then h ⟨s, hs⟩ else 0
  choose m hm hle using fun t h => exists_unlikely hN (hfit (past t h) t)
  have hω : ∀ t, follow m t = m t fun s => follow m s := fun t => by rw [follow, tape_eq]
  have hsame : ∀ t, x (follow m) t = x (past t fun s => follow m s) t := fun t => by
    rw [hx]
    refine learnQuotes_congr fun s hs => Set.ext fun w => forall₂_congr fun i hi => ?_
    simp only [past, dite_eq_left (hi.trans_le hs)]
  refine ⟨follow m, x (follow m), hfit _, fun t => ?_, fun j k n => ?_⟩
  · rw [hsame, hω]
    exact hle t fun s => follow m s
  have h2 := (hspec (follow m)).2.2.2 j (fun t => some {(t, follow m t)})
    (numbers_observed fun t => by rw [hω]; exact hm t _) k n (given_shown _ n)
  have h3 : lessons (fun t => some ({(t, follow m t)} : Finset (ℕ × ℕ))) n = n := by
    simp [lessons]
  have h4 : ∀ y t, (numberLesson N (claim j) (signal j)).missed (· ∪ ·)
      (fun t => some {(t, follow m t)}) y t = signal j t (fun s => y s) (y t) {(t, follow m t)} *
        (y (t + 1) ∅ (claim j t {(t, follow m t)}) -
          y t {(t, follow m t)} (claim j t {(t, follow m t)})) := fun y t => by
    simp only [Lesson.missed, Option.elim_some, numberLesson, Finset.union_empty]
  rw [h3] at h2
  simp only [h4] at h2
  rw [hx]
  exact h2

end Numbers

end Rati.Market
