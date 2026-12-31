/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.AsymmetricSharedOntologies
import Mathlib.NumberTheory.Harmonic.Int

/-!
# Rarely Asked Questions

A learner answers yes/no questions about many concepts, some asked often and some hardly ever. The
recovery theorems in `StochasticReflectiveEquilibria` give every question the same error allowance,
which grows like the square root of the whole run. That says nothing about a question asked ten
times in a run of ten thousand. This matters most when concepts keep being split, since every split
creates concepts that are asked about less often.

## Results

* **`questions_recover_at_own_rate`**: when one question is asked per round, the existing forecaster
  already treats each question separately. Its calibration error for a question is bounded by that
  question's own count (`one_question_miss_le`), and the allowance for recovering its value is about
  `√(m * n)` for a question asked `n` times. The run length enters only through a harmonic number.
* **`groups_recover_at_own_rate`**: when groups overlap, the errors of a large group can steer the
  forecast at the few rounds a small one gets. `ownForecast` divides each group's error by its count
  first, and then every group is again charged for its own rounds (`own_potential_le`). Priorities
  decide which groups get the smaller allowance.
* **`certified_split_learns_at_own_rates`**: after a certified split, tracking the old concepts as
  overlapping groups keeps them accurate at a rate set by how often any of their parts was asked,
  whatever the number of parts. Rareness costs only the new distinctions.
* **`no_estimate_beats_own_count`**: no method can do better than a constant times `1 / √n` from `n`
  yes/no answers, so the dependence on a question's own count is not an artefact. It is a case of
  `no_estimate_spots_change`, which allows chances that vary from answer to answer.

The tool behind the first three is `noise_expected`: sampling noise divided by a group's random
count is controlled by the harmonic number of that count.

## What is not sharp

The factor `m + 2` charges a rare question for the whole forecast grid. `RunningAverage` avoids the
grid when responses are anchored. The failure probability enters as `1 / δ` because the argument
uses second moments. `SharpNoise` replaces it by a logarithm. After a split into `k` parts, the
allowance for a part carries an extra factor `√k` beyond its own count. The priorities in that
theorem are chosen for the proof. In simulation, equal priorities serve the parts better and the
old concept just as well.
-/

namespace Rati.Values.RareQuestions

open scoped BigOperators
open Rati.LogicalInduction.OnlineCalibration
open Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.ContextualBanditLI Rati.LogicalInduction.BanditOmniprediction
open Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction

/-! ## §1. Yes/no answers, counts, and noise measured against a group's own count -/

section Noise

variable {ι : Type*}

/-- The chance of the answers `h` when, after the answers `h₀`, a yes has chance `r t h₀`. -/
def law (r : (t : ℕ) → (Fin t → Bool) → ℚ) : (T : ℕ) → (Fin T → Bool) → ℚ
  | 0, _ => 1
  | T + 1, h =>
    law r T (Fin.init h) *
      (if h (Fin.last T) then r T (Fin.init h) else 1 - r T (Fin.init h))

theorem law_snoc (r : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ) (h₀ : Fin T → Bool) (b : Bool) :
    law r (T + 1) (Fin.snoc h₀ b) = law r T h₀ * (if b then r T h₀ else 1 - r T h₀) := by
  conv_lhs => unfold law
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem law_nonneg {r : (t : ℕ) → (Fin t → Bool) → ℚ} (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1)
    (T : ℕ) (h : Fin T → Bool) : 0 ≤ law r T h := by
  induction T with
  | zero => exact zero_le_one
  | succ T ih =>
    refine mul_nonneg (ih _) ?_
    split_ifs
    · exact (hr _ _).1
    · linarith [(hr T (Fin.init h)).2]

/-- One more answer changes an expectation by averaging over that answer. -/
theorem sum_law_succ (r : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ) (f : (Fin (T + 1) → Bool) → ℚ) :
    ∑ h, law r (T + 1) h * f h = ∑ h₀, law r T h₀ *
      (r T h₀ * f (Fin.snoc h₀ true) + (1 - r T h₀) * f (Fin.snoc h₀ false)) := by
  rw [sum_fin_succ_eq_sum_snoc]
  refine Finset.sum_congr rfl fun h₀ _ => ?_
  rw [Fintype.sum_bool, law_snoc, law_snoc]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

theorem law_sum_one (r : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ) : ∑ h, law r T h = 1 := by
  induction T with
  | zero => simp [law]
  | succ T ih =>
    have h := sum_law_succ r T fun _ => 1
    simp only [mul_one, add_sub_cancel] at h
    rw [h, ih]

/-- The law of the performative forecaster is the general one for the chances it induces. -/
theorem perfPathProb_eq_law [Fintype ι] (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ) (T : ℕ) (h : Fin T → Bool) :
    perfPathProb g m Y T h = law (fun t h₀ => Y t h₀ (perfStochForecast g m t h₀)) T h := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [perfPathProb, law, ih]

variable [DecidableEq ι]

/-- How often group `i` has been active. `S t h₀` is the set of groups active at round `t`, which
may depend on the answers so far. -/
def asked (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι) : (t : ℕ) → (Fin t → Bool) → ℕ
  | 0, _ => 0
  | t + 1, h => asked S i t (Fin.init h) + if i ∈ S t (Fin.init h) then 1 else 0

theorem asked_snoc (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι) (t : ℕ) (h₀ : Fin t → Bool)
    (b : Bool) :
    asked S i (t + 1) (Fin.snoc h₀ b) = asked S i t h₀ + if i ∈ S t h₀ then 1 else 0 := by
  conv_lhs => unfold asked
  simp only [Fin.init_snoc]

theorem asked_le (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι) (T : ℕ) (h : Fin T → Bool) :
    asked S i T h ≤ T := by
  induction T with
  | zero => exact le_rfl
  | succ T ih =>
    have := ih (Fin.init h)
    simp only [asked]
    split_ifs <;> omega

/-- The answers before round `t`. -/
abbrev before {T : ℕ} (h : Fin T → Bool) (t : Fin T) : Fin t → Bool :=
  pathPrefix (Nat.le_of_lt t.2) h

/-- The rounds at which group `i` was active. -/
def rounds (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι) (T : ℕ) (h : Fin T → Bool) :
    Finset (Fin T) :=
  Finset.univ.filter fun t => i ∈ S t (before h t)

/-- Sum of `y` over the rounds at which group `i` was active. -/
def total (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι)
    (y : (t : ℕ) → (Fin t → Bool) → Bool → ℚ) (T : ℕ) (h : Fin T → Bool) : ℚ :=
  adaptQueryMartSum (fun t h₀ b => if i ∈ S t h₀ then y t h₀ b else 0) T h

theorem total_snoc (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι)
    (y : (t : ℕ) → (Fin t → Bool) → Bool → ℚ) (T : ℕ) (h₀ : Fin T → Bool) (b : Bool) :
    total S i y (T + 1) (Fin.snoc h₀ b) =
      total S i y T h₀ + if i ∈ S T h₀ then y T h₀ b else 0 :=
  adaptQueryMartSum_snoc _ T h₀ b

theorem total_eq_sum_rounds (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι)
    (y : (t : ℕ) → (Fin t → Bool) → Bool → ℚ) (T : ℕ) (h : Fin T → Bool) :
    total S i y T h =
      ∑ t ∈ rounds S i T h, y t (before h t) (h t) := by
  rw [rounds, Finset.sum_filter]
  rfl

theorem asked_eq_total (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι) (T : ℕ)
    (h : Fin T → Bool) : (asked S i T h : ℚ) = total S i (fun _ _ _ => 1) T h := by
  induction T with
  | zero => simp [asked, total, adaptQueryMartSum]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [asked_snoc, total_snoc, ← ih]
    push_cast
    split_ifs <;> simp

theorem card_rounds (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι) (T : ℕ)
    (h : Fin T → Bool) : (rounds S i T h).card = asked S i T h := by
  have := asked_eq_total S i T h
  rw [total_eq_sum_rounds, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this.symm

theorem total_eq_zero (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (i : ι)
    (y : (t : ℕ) → (Fin t → Bool) → Bool → ℚ) {T : ℕ} {h : Fin T → Bool}
    (h0 : asked S i T h = 0) : total S i y T h = 0 := by
  rw [total_eq_sum_rounds, Finset.card_eq_zero.mp ((card_rounds S i T h).trans h0)]
  rfl

/-- Sampling noise of group `i` in forecast bin `k`: answers minus their chances. -/
def noise (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (F r : (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (i : ι) (k : Fin (m + 2)) : (T : ℕ) → (Fin T → Bool) → ℚ :=
  total S i fun t h₀ b => tentWeight m k (F t h₀) * (boolToRat b - r t h₀)

private theorem harmonic_mono : Monotone harmonic := monotone_nat_of_le_succ fun n => by
  rw [harmonic_succ]
  have : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ)⁻¹ := by positivity
  linarith

/-- **Noise Scales With a Group's Own Count**: on average, the squared noise of a group divided by
its count is at most a quarter of the harmonic number of that count. The count may be random and
may depend on the answers. -/
theorem noise_expected (S : (t : ℕ) → (Fin t → Bool) → Finset ι)
    {F r : (t : ℕ) → (Fin t → Bool) → ℚ} (hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1)
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (m : ℕ) (i : ι) (T : ℕ) :
    ∑ h, law r T h * ((∑ k, noise S F r m i k T h ^ 2) / asked S i T h -
      harmonic (asked S i T h) / 4) ≤ 0 := by
  induction T with
  | zero => simp [asked]
  | succ T ih =>
    rw [sum_law_succ]
    refine (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left ?_ (law_nonneg hr T h₀)).trans
      ih
    simp only [noise, total_snoc, asked_snoc]
    by_cases hi : i ∈ S T h₀
    · simp only [hi, ↓reduceIte, boolToRat, Bool.false_eq_true]
      set M : Fin (m + 2) → ℚ := fun k =>
        total S i (fun t h₀ b => tentWeight m k (F t h₀) *
          ((if b = true then (1 : ℚ) else 0) - r t h₀)) T h₀ with hM
      set n : ℕ := asked S i T h₀ with hn
      set ρ : ℚ := r T h₀ with hρ
      have hsq := tentWeight_sq_sum_le_one m (hF T h₀).1 (hF T h₀).2
      have hsq0 : 0 ≤ ∑ k : Fin (m + 2), tentWeight m k (F T h₀) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hvar : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
      have hvar0 : 0 ≤ ρ * (1 - ρ) := mul_nonneg (hr T h₀).1 (by linarith [(hr T h₀).2])
      have hexp : ρ * ∑ k, (M k + tentWeight m k (F T h₀) * (1 - ρ)) ^ 2 +
          (1 - ρ) * ∑ k, (M k + tentWeight m k (F T h₀) * (0 - ρ)) ^ 2 =
          ∑ k, M k ^ 2 + ρ * (1 - ρ) * ∑ k, tentWeight m k (F T h₀) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hMn : (∑ k, M k ^ 2) / ((n : ℚ) + 1) ≤ (∑ k, M k ^ 2) / n := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · have hz : ∑ k, M k ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by
            rw [show M k = 0 from total_eq_zero S i _ h0]
            simp
          simp [hz]
        · exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (by exact_mod_cast hpos) (by linarith)
      have hadd : (∑ k, M k ^ 2 + ρ * (1 - ρ) * ∑ k, tentWeight m k (F T h₀) ^ 2) /
          ((n : ℚ) + 1) ≤ (∑ k, M k ^ 2) / n + ((n : ℚ) + 1)⁻¹ / 4 := by
        rw [add_div]
        refine add_le_add hMn ?_
        rw [div_le_iff₀ (by positivity)]
        have hn1 : ((n : ℚ) + 1)⁻¹ / 4 * ((n : ℚ) + 1) = 1 / 4 := by field_simp
        rw [hn1]
        nlinarith
      rw [harmonic_succ]
      push_cast
      rw [← hexp, add_div, mul_div_assoc, mul_div_assoc] at hadd
      linarith
    · simp only [hi, ↓reduceIte, add_zero]
      linarith

variable [Fintype ι]

/-- Answers for which every group's noise is small against its own count. `δ i` is the share of the
failure probability spent on group `i`. -/
def quiet (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (F r : (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (δ : ι → ℚ) (T : ℕ) : Finset (Fin T → Bool) :=
  Finset.univ.filter fun h =>
    ∀ i, ∑ k, noise S F r m i k T h ^ 2 ≤ asked S i T h * (harmonic T / (4 * δ i))

theorem quiet_prob (S : (t : ℕ) → (Fin t → Bool) → Finset ι)
    {F r : (t : ℕ) → (Fin t → Bool) → ℚ} (hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1)
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (m : ℕ) {δ : ι → ℚ} (hδ : ∀ i, 0 < δ i) (T : ℕ) :
    1 - ∑ i, δ i ≤ ∑ h ∈ quiet S F r m δ T, law r T h := by
  rw [quiet, rat_complement_prob (law_sum_one r T)]
  refine sub_le_sub_left ?_ 1
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun h hh => ?_))
      (Finset.sum_nonneg fun i _ => (hδ i).le)
    exact absurd (fun i => by simp [noise, total, adaptQueryMartSum, asked])
      (Finset.mem_filter.mp hh).2
  have hH : 0 < harmonic T := harmonic_pos hT.ne'
  set V : ι → (Fin T → Bool) → ℚ := fun i h =>
    (∑ k, noise S F r m i k T h ^ 2) / asked S i T h with hV
  have hV0 : ∀ i h, 0 ≤ V i h := fun i h =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hEV : ∀ i, ∑ h, law r T h * V i h ≤ harmonic T / 4 := fun i => by
    have h1 := noise_expected S hF hr m i T
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    have h2 : ∑ h, law r T h * (harmonic (asked S i T h) / 4) ≤ harmonic T / 4 := by
      calc _ ≤ ∑ h, law r T h * (harmonic T / 4) := Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left (by linarith [harmonic_mono (asked_le S i T h)])
              (law_nonneg hr T h)
        _ = harmonic T / 4 := by rw [← Finset.sum_mul, law_sum_one, one_mul]
    linarith
  set Q : (Fin T → Bool) → ℚ := fun h => ∑ i, 4 * δ i / harmonic T * V i h with hQ
  have hc : ∀ i, 0 ≤ 4 * δ i / harmonic T := fun i =>
    div_nonneg (by linarith [hδ i]) hH.le
  have hQ0 : ∀ h, 0 ≤ Q h := fun h => Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hV0 i h)
  have hsub : Finset.univ.filter (fun h : Fin T → Bool =>
      ¬ ∀ i, ∑ k, noise S F r m i k T h ^ 2 ≤ asked S i T h * (harmonic T / (4 * δ i))) ⊆
      Finset.univ.filter fun h => 1 ≤ Q h := fun h hh => by
    obtain ⟨i, hi⟩ := not_forall.mp (Finset.mem_filter.mp hh).2
    push Not at hi
    have hn : 0 < (asked S i T h : ℚ) := by
      rcases Nat.eq_zero_or_pos (asked S i T h) with h0 | hpos
      · have hz : ∑ k, noise S F r m i k T h ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by
          rw [noise, total_eq_zero S i _ h0]
          simp
        rw [hz, h0] at hi
        simp at hi
      · exact_mod_cast hpos
    have h4 : 0 < 4 * δ i := by linarith [hδ i]
    have hVi : harmonic T / (4 * δ i) < V i h := by
      rw [hV]
      dsimp only
      rw [lt_div_iff₀ hn, mul_comm]
      exact hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hδi := (hδ i).ne'
    calc (1 : ℚ) = 4 * δ i / harmonic T * (harmonic T / (4 * δ i)) := by field_simp
      _ ≤ 4 * δ i / harmonic T * V i h := mul_le_mul_of_nonneg_left hVi.le (hc i)
      _ ≤ Q h := Finset.single_le_sum (f := fun i => 4 * δ i / harmonic T * V i h)
          (fun i _ => mul_nonneg (hc i) (hV0 i h)) (Finset.mem_univ i)
  calc _ ≤ ∑ h ∈ Finset.univ.filter (fun h => 1 ≤ Q h), law r T h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => law_nonneg hr T h
    _ ≤ (∑ h, law r T h * Q h) / 1 := rat_markov_ineq (law_nonneg hr T) hQ0 one_pos
    _ = ∑ i, 4 * δ i / harmonic T * ∑ h, law r T h * V i h := by
        rw [div_one]
        simp only [hQ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => by ring
    _ ≤ ∑ i, 4 * δ i / harmonic T * (harmonic T / 4) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hEV i) (hc i)
    _ = ∑ i, δ i := Finset.sum_congr rfl fun i _ => by field_simp

end Noise

/-! ## §2. Forecasting errors: one question at a time, and overlapping groups -/

section Miss

variable {ι : Type*} [DecidableEq ι]

/-- Calibration error of group `i` in forecast bin `k`: answers minus forecasts. -/
def miss (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (F : (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (i : ι) (k : Fin (m + 2)) : (T : ℕ) → (Fin T → Bool) → ℚ :=
  total S i fun t h₀ b => tentWeight m k (F t h₀) * (boolToRat b - F t h₀)

private theorem sq_step (m : ℕ) (M : Fin (m + 2) → ℚ) {p y : ℚ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    ∑ k, (M k + tentWeight m k p * (y - p)) ^ 2 ≤
      ∑ k, M k ^ 2 + 2 * ((∑ k, M k * tentWeight m k p) * (y - p)) + 1 := by
  have hexp : ∑ k, (M k + tentWeight m k p * (y - p)) ^ 2 =
      ∑ k, M k ^ 2 + 2 * ((∑ k, M k * tentWeight m k p) * (y - p)) +
        (y - p) ^ 2 * ∑ k, tentWeight m k p ^ 2 := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 := tentWeight_sq_sum_le_one m hp.1 hp.2
  have h0 : 0 ≤ ∑ k : Fin (m + 2), tentWeight m k p ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (y - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2, hy.1, hy.2]
  rw [hexp]
  nlinarith [sq_nonneg (y - p)]

variable [Fintype ι]

/-- Weights that select the question asked. -/
def pick (q : (t : ℕ) → (Fin t → Bool) → ι) (i : ι) (t : ℕ) (h₀ : Fin t → Bool) : ℚ :=
  if q t h₀ = i then 1 else 0

omit [Fintype ι] in
theorem pick_in_unit (q : (t : ℕ) → (Fin t → Bool) → ι) (i : ι) (t : ℕ) (h₀ : Fin t → Bool) :
    0 ≤ pick q i t h₀ ∧ pick q i t h₀ ≤ 1 := by
  unfold pick
  split_ifs <;> norm_num

theorem perfStochState_eq_miss (q : (t : ℕ) → (Fin t → Bool) → ι) (m : ℕ) (i : ι)
    (k : Fin (m + 2)) (T : ℕ) (h : Fin T → Bool) :
    perfStochState (pick q) m T h (i, k) =
      miss (fun t h₀ => {q t h₀}) (perfStochForecast (pick q) m) m i k T h := by
  induction T with
  | zero => simp [perfStochState, miss, total, adaptQueryMartSum]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [perfStochState_snoc, miss, total_snoc, ← miss, ih]
    congr 1
    simp only [pick, Finset.mem_singleton, eq_comm (a := i), perfStochForecast]
    split_ifs <;> simp

/-- **One Question at a Time, Every Question Already Pays Only for Itself**: under the existing
forecaster, the squared calibration error of a question is at most three times the number of times
it was asked. Neither the length of the run nor the other questions enter. -/
theorem one_question_miss_le (q : (t : ℕ) → (Fin t → Bool) → ι) (m : ℕ) (i : ι) (T : ℕ)
    (h : Fin T → Bool) :
    ∑ k, miss (fun t h₀ => {q t h₀}) (perfStochForecast (pick q) m) m i k T h ^ 2 ≤
      3 * asked (fun t h₀ => {q t h₀}) i T h := by
  induction T with
  | zero => simp [miss, total, adaptQueryMartSum, asked]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    simp only [miss, total_snoc, asked_snoc, Finset.mem_singleton]
    by_cases hi : i = q T h₀
    · simp only [hi, ↓reduceIte]
      rw [← hi]
      set p := perfStochForecast (pick q) m T h₀ with hp
      have hpu := perfStochForecast_in_unit (pick q) m T h₀
      set M : Fin (m + 2) → ℚ := fun k => total (fun t h₀ => {q t h₀}) i
        (fun t h₀ b => tentWeight m k (perfStochForecast (pick q) m t h₀) *
          (boolToRat b - perfStochForecast (pick q) m t h₀)) T h₀ with hM
      have hdir : adaptMultiCalDir (pick q) m (perfStochState (pick q) m T h₀) T h₀ p =
          ∑ k, M k * tentWeight m k p := by
        unfold adaptMultiCalDir
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [perfStochState_eq_miss]
          simp [pick, hi, hM, miss]
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [pick, ← hi, Ne.symm hj]
        · simp
      have hsteer : (∑ k, M k * tentWeight m k p) * (boolToRat b - p) ≤ 1 := by
        rw [← hdir]
        exact (defensiveForecast_steering_bound _
          (adaptMultiCalDir_lip (pick_in_unit q) m _ T h₀) _ (boolToRat_in_unit b).1
          (boolToRat_in_unit b).2).trans (div_two_pow_bisectSteps_le_one _)
      have := sq_step m M hpu (boolToRat_in_unit b)
      have hih := ih h₀
      simp only [miss] at hih
      push_cast
      linarith
    · simp only [hi, ↓reduceIte, add_zero]
      exact ih h₀

/-- One step of the reweighted forecaster. Each active group's error is divided by its count and
multiplied by the group's priority before it gets a say in the forecast. The bisection error at
round `t` is at most `1 / (t + 1)`. -/
def ownAction (prio : ι → ℚ) (m : ℕ) (active : Finset ι) (n : ι → ℕ) (E : ι × Fin (m + 2) → ℚ)
    (t : ℕ) : ℚ :=
  let G : ι × Fin (m + 2) → ℚ := fun ik =>
    if ik.1 ∈ active then prio ik.1 * E ik / (n ik.1 + 1) else 0
  defensiveForecast (fun p => ∑ ik, G ik * tentWeight m ik.2 p)
    (bisectStepsFor ((∑ ik, |G ik|) * (m + 1)) (1 / (t + 1)))

theorem ownAction_steer (prio : ι → ℚ) (m : ℕ) (active : Finset ι) (n : ι → ℕ)
    (E : ι × Fin (m + 2) → ℚ) (t : ℕ) {y : ℚ} (hy : 0 ≤ y ∧ y ≤ 1) :
    ∑ i ∈ active, prio i * ((∑ k, E (i, k) * tentWeight m k (ownAction prio m active n E t)) /
      (n i + 1) * (y - ownAction prio m active n E t)) ≤ 1 / (t + 1) := by
  set G : ι × Fin (m + 2) → ℚ := fun ik =>
    if ik.1 ∈ active then prio ik.1 * E ik / (n ik.1 + 1) else 0 with hG
  have h := (defensiveForecast_steering_bound (fun p => ∑ ik, G ik * tentWeight m ik.2 p)
    (IsLipschitzOnUnit.sum_mul G (fun ik => tentWeight m ik.2) fun ik => tentWeight_lip m ik.2)
    (bisectStepsFor ((∑ ik, |G ik|) * (m + 1)) (1 / (t + 1))) hy.1 hy.2).trans
      (div_two_pow_bisectStepsFor_le _ (by positivity))
  refine le_trans (le_of_eq ?_) h
  change _ = (∑ ik, G ik * tentWeight m ik.2 (ownAction prio m active n E t)) *
    (y - ownAction prio m active n E t)
  rw [Fintype.sum_prod_type, Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ active)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hG, hi, ↓reduceIte]
    ring
  · intro i _ hi
    rw [Finset.sum_eq_zero fun k _ => by simp [hG, hi], zero_mul]

/-- Errors kept by the reweighted forecaster. -/
def ownState (prio : ι → ℚ) (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ) :
    (t : ℕ) → (Fin t → Bool) → ι × Fin (m + 2) → ℚ
  | 0, _ => fun _ => 0
  | t + 1, h =>
    let h₀ := Fin.init h
    let E := ownState prio S m t h₀
    let p := ownAction prio m (S t h₀) (fun i => asked S i t h₀) E t
    fun ik => E ik +
      if ik.1 ∈ S t h₀ then tentWeight m ik.2 p * (boolToRat (h (Fin.last t)) - p) else 0

/-- The **own-count forecaster** for groups that may overlap, with priorities `prio`. -/
def ownForecast (prio : ι → ℚ) (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ) (t : ℕ)
    (h : Fin t → Bool) : ℚ :=
  ownAction prio m (S t h) (fun i => asked S i t h) (ownState prio S m t h) t

theorem ownForecast_in_unit (prio : ι → ℚ) (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ)
    (t : ℕ) (h : Fin t → Bool) : 0 ≤ ownForecast prio S m t h ∧ ownForecast prio S m t h ≤ 1 :=
  defensiveForecast_in_unit _ _

theorem ownState_eq_miss (prio : ι → ℚ) (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ) (i : ι)
    (k : Fin (m + 2)) (T : ℕ) (h : Fin T → Bool) :
    ownState prio S m T h (i, k) = miss S (ownForecast prio S m) m i k T h := by
  induction T with
  | zero => simp [ownState, miss, total, adaptQueryMartSum]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [miss, total_snoc, ← miss, ← ih]
    simp only [ownState, Fin.init_snoc, Fin.snoc_last]
    rfl

omit [Fintype ι] in
private theorem miss_step {F : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1) (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ)
    (i : ι) (T : ℕ) (h₀ : Fin T → Bool) (b : Bool) :
    (∑ k, miss S F m i k (T + 1) (Fin.snoc h₀ b) ^ 2) / asked S i (T + 1) (Fin.snoc h₀ b) ≤
      (∑ k, miss S F m i k T h₀ ^ 2) / asked S i T h₀ + if i ∈ S T h₀ then
        2 * ((∑ k, miss S F m i k T h₀ * tentWeight m k (F T h₀)) / (asked S i T h₀ + 1) *
          (boolToRat b - F T h₀)) + ((asked S i T h₀ + 1 : ℕ) : ℚ)⁻¹ else 0 := by
  set M : Fin (m + 2) → ℚ := fun k => miss S F m i k T h₀ with hM
  simp only [miss, total_snoc, asked_snoc]
  by_cases hi : i ∈ S T h₀
  · simp only [hi, ↓reduceIte]
    have hstep := sq_step m M (hF T h₀) (boolToRat_in_unit b)
    have hn : (0 : ℚ) < (asked S i T h₀ : ℚ) + 1 := by positivity
    have hMn : (∑ k, M k ^ 2) / ((asked S i T h₀ : ℚ) + 1) ≤ (∑ k, M k ^ 2) / asked S i T h₀ := by
      rcases Nat.eq_zero_or_pos (asked S i T h₀) with h0 | hpos
      · have hz : ∑ k, M k ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by
          rw [show M k = 0 from total_eq_zero S i _ h0]
          simp
        simp [hz]
      · exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by exact_mod_cast hpos) (by linarith)
    push_cast
    calc _ ≤ (∑ k, M k ^ 2 + 2 * ((∑ k, M k * tentWeight m k (F T h₀)) *
            (boolToRat b - F T h₀)) + 1) / ((asked S i T h₀ : ℚ) + 1) :=
          div_le_div_of_nonneg_right hstep hn.le
      _ = (∑ k, M k ^ 2) / ((asked S i T h₀ : ℚ) + 1) +
          (2 * ((∑ k, M k * tentWeight m k (F T h₀)) / (asked S i T h₀ + 1) *
            (boolToRat b - F T h₀)) + ((asked S i T h₀ : ℚ) + 1)⁻¹) := by
          field_simp
          ring
      _ ≤ _ := add_le_add hMn le_rfl
  · simp only [hi, ↓reduceIte, add_zero]
    exact le_rfl

/-- **Overlapping Groups Pay Only for Their Own Rounds, Family by Family**: let `Θ` be a family of
groups that are only ever active among themselves. For the own-count forecaster, the squared
calibration errors in the family, each divided by its group's count and weighted by its priority,
add up to a logarithm. Groups outside the family do not enter. -/
theorem own_potential_le {prio : ι → ℚ} (hprio : ∀ i, 0 ≤ prio i)
    (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ) {Θ : Finset ι}
    (hΘ : ∀ t h₀, Disjoint (S t h₀) Θ ∨ S t h₀ ⊆ Θ) (T : ℕ) (h : Fin T → Bool) :
    ∑ i ∈ Θ, prio i * ((∑ k, miss S (ownForecast prio S m) m i k T h ^ 2) / asked S i T h) ≤
      2 * harmonic T + ∑ i ∈ Θ, prio i * harmonic (asked S i T h) := by
  induction T with
  | zero => simp [asked]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    have hih := ih h₀
    have hinc : harmonic (T + 1) = harmonic T + ((T : ℚ) + 1)⁻¹ := by
      rw [harmonic_succ]
      push_cast
      rfl
    have hinv : (0 : ℚ) ≤ ((T : ℚ) + 1)⁻¹ := by positivity
    have hterm := fun i => mul_le_mul_of_nonneg_left
      (miss_step (ownForecast_in_unit prio S m) S m i T h₀ b) (hprio i)
    have hharm : ∀ i, harmonic (asked S i (T + 1) (Fin.snoc h₀ b)) = harmonic (asked S i T h₀) +
        if i ∈ S T h₀ then ((asked S i T h₀ + 1 : ℕ) : ℚ)⁻¹ else 0 := fun i => by
      rw [asked_snoc]
      split_ifs
      · exact harmonic_succ _
      · simp
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    simp only [hharm, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rcases hΘ T h₀ with hdis | hsub
    · have hout : ∀ i ∈ Θ, i ∉ S T h₀ := fun i hi hS => Finset.disjoint_left.mp hdis hS hi
      have hz : ∀ f : ι → ℚ, ∑ i ∈ Θ, (if i ∈ S T h₀ then f i else 0) = 0 := fun f =>
        Finset.sum_eq_zero fun i hi => by simp [hout i hi]
      rw [hz, hz, hinc]
      linarith
    · have hin : ∀ f : ι → ℚ, ∑ i ∈ Θ, (if i ∈ S T h₀ then f i else 0) = ∑ i ∈ S T h₀, f i :=
        fun f => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      have hsteer := ownAction_steer prio m (S T h₀) (fun i => asked S i T h₀)
        (ownState prio S m T h₀) T (boolToRat_in_unit b)
      simp only [ownState_eq_miss] at hsteer
      change ∑ i ∈ S T h₀, prio i * ((∑ k, miss S (ownForecast prio S m) m i k T h₀ *
        tentWeight m k (ownForecast prio S m T h₀)) / (asked S i T h₀ + 1) *
          (boolToRat b - ownForecast prio S m T h₀)) ≤ 1 / (T + 1) at hsteer
      rw [hin, hin, hinc, Finset.sum_add_distrib]
      have hdouble : ∀ x : ι → ℚ, ∑ i ∈ S T h₀, prio i * (2 * x i) =
          2 * ∑ i ∈ S T h₀, prio i * x i := fun x => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hdouble]
      rw [one_div] at hsteer
      linarith

/-- For the own-count forecaster, a group's squared calibration error is at most its own count
times a logarithm of the run length. The factor depends on the priorities in the group's family
only. -/
theorem own_miss_le {prio : ι → ℚ} (hprio : ∀ i, 0 < prio i)
    (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ) {Θ : Finset ι}
    (hΘ : ∀ t h₀, Disjoint (S t h₀) Θ ∨ S t h₀ ⊆ Θ) {i : ι} (hi : i ∈ Θ) (T : ℕ)
    (h : Fin T → Bool) :
    ∑ k, miss S (ownForecast prio S m) m i k T h ^ 2 ≤
      asked S i T h * ((2 + ∑ j ∈ Θ, prio j) * harmonic T / prio i) := by
  rcases Nat.eq_zero_or_pos (asked S i T h) with h0 | hpos
  · have hz : ∑ k, miss S (ownForecast prio S m) m i k T h ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [miss, total_eq_zero S i _ h0]
        simp
    simp [hz, h0]
  · have hn : (0 : ℚ) < asked S i T h := by exact_mod_cast hpos
    rw [← div_le_iff₀' hn, le_div_iff₀' (hprio i)]
    have h1 := Finset.single_le_sum
      (f := fun i => prio i *
        ((∑ k, miss S (ownForecast prio S m) m i k T h ^ 2) / asked S i T h))
      (fun i _ => mul_nonneg (hprio i).le
        (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))) hi
    have h2 : ∑ i ∈ Θ, prio i * harmonic (asked S i T h) ≤ (∑ i ∈ Θ, prio i) * harmonic T := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (harmonic_mono (asked_le S i T h)) (hprio i).le
    have h3 := own_potential_le (fun i => (hprio i).le) S m hΘ T h
    linarith

end Miss

/-! ## §3. Recovering values at a group's own rate -/

section Recovery

variable {ι : Type*} [DecidableEq ι]

/-- Error allowance for a group active `n` times. Divided by `n` it decays like `√(m * A / n)`. -/
def rate (m n : ℕ) (A : ℚ) : ℚ := ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (n * A))

/-- Chances minus forecasts, by bin. This is what recovery needs and the forecaster never sees. -/
def drift (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (F r : (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (i : ι) (k : Fin (m + 2)) : (T : ℕ) → (Fin T → Bool) → ℚ :=
  total S i fun t h₀ _ => tentWeight m k (F t h₀) * (r t h₀ - F t h₀)

theorem drift_eq (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (F r : (t : ℕ) → (Fin t → Bool) → ℚ)
    (m : ℕ) (i : ι) (k : Fin (m + 2)) (T : ℕ) (h : Fin T → Bool) :
    drift S F r m i k T h = miss S F m i k T h - noise S F r m i k T h := by
  simp only [drift, miss, noise, total_eq_sum_rounds, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem drift_l1_le {S : (t : ℕ) → (Fin t → Bool) → Finset ι}
    {F r : (t : ℕ) → (Fin t → Bool) → ℚ} {m : ℕ} {T : ℕ} {h : Fin T → Bool} {i : ι} {A B : ℚ}
    (hnoise : ∑ k, noise S F r m i k T h ^ 2 ≤ asked S i T h * B)
    (hmiss : ∑ k, miss S F m i k T h ^ 2 ≤ asked S i T h * A) :
    ∑ k, |drift S F r m i k T h| ≤ rate m (asked S i T h) (2 * A + 2 * B) := by
  have hsq : ∑ k, drift S F r m i k T h ^ 2 ≤ asked S i T h * (2 * A + 2 * B) := by
    calc ∑ k, drift S F r m i k T h ^ 2
        ≤ ∑ k, (2 * miss S F m i k T h ^ 2 + 2 * noise S F r m i k T h ^ 2) :=
          Finset.sum_le_sum fun k _ => by
            rw [drift_eq]
            nlinarith [sq_nonneg (miss S F m i k T h + noise S F r m i k T h)]
      _ = 2 * ∑ k, miss S F m i k T h ^ 2 + 2 * ∑ k, noise S F r m i k T h ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (asked S i T h * A) + 2 * (asked S i T h * B) := by linarith
      _ = _ := by ring
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 2)))
    (fun k => |drift S F r m i k T h|)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  simp only [sq_abs] at hcs
  exact abs_le_of_sq_le_sq' ((hcs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))).trans
    (le_ratCeilSqrt_sq _)) (ratCeilSqrt_pos _).le |>.2

/-- **Recovery at a Group's Own Rate**: if a group's squared calibration error is at most
`asked * A` and its squared sampling noise at most `asked * B`, its forecasts approach its value
interval at a rate set by how often it was active. The response only has to be anchored to the
interval at those rounds. -/
theorem cone_recovery {S : (t : ℕ) → (Fin t → Bool) → Finset ι}
    {F r : (t : ℕ) → (Fin t → Bool) → ℚ} (hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1) {m : ℕ}
    {T : ℕ} {h : Fin T → Bool} {i : ι} {A B : ℚ}
    (hnoise : ∑ k, noise S F r m i k T h ^ 2 ≤ asked S i T h * B)
    (hmiss : ∑ k, miss S F m i k T h ^ 2 ≤ asked S i T h * A)
    {lo hi α δ_s : ℚ} (hv : lo ≤ hi) (hα : α ≠ 1) (hδ_s : 0 ≤ δ_s)
    (hanch : ∀ t ∈ rounds S i T h, ∃ v, lo ≤ v ∧ v ≤ hi ∧
      |r t (before h t) - ((1 - α) * v + α * F t (before h t))| ≤ δ_s) :
    ∑ t ∈ rounds S i T h, distToInterval lo hi (F t (before h t)) ≤
      (rate m (asked S i T h) (2 * A + 2 * B) + δ_s * asked S i T h) / |1 - α| +
        2 / (m + 1) * asked S i T h := by
  have h1α : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr hα.symm)
  have hmaster := tent_l1_cal_implies_cone_l1_recovery m T
    (fun t => if i ∈ S t (before h t) then 1 else 0) (fun t => F t (before h t))
    (fun t => r t (before h t)) (fun t => by split_ifs <;> norm_num)
    (fun t => hF _ _) hv hα hδ_s fun t ht =>
      hanch t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hne
        exact ht (by simp [hne])⟩)
  have hd : ∑ k : Fin (m + 2), |∑ t : Fin T, (if i ∈ S t (before h t) then (1 : ℚ) else 0) *
      tentWeight m k (F t (before h t)) * (r t (before h t) - F t (before h t))| =
        ∑ k, |drift S F r m i k T h| := by
    refine Finset.sum_congr rfl fun k _ => congrArg abs (Finset.sum_congr rfl fun t _ => ?_)
    dsimp only
    split_ifs <;> ring
  have hn : ∑ t : Fin T, (if i ∈ S t (before h t) then (1 : ℚ) else 0) = asked S i T h := by
    rw [asked_eq_total]
    rfl
  have hl : ∑ t : Fin T, (if i ∈ S t (before h t) then (1 : ℚ) else 0) *
      distToInterval lo hi (F t (before h t)) =
        ∑ t ∈ rounds S i T h, distToInterval lo hi (F t (before h t)) := by
    rw [rounds, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  dsimp only at hmaster
  rw [hd, hn, hl] at hmaster
  have hdr := drift_l1_le hnoise hmiss
  rw [show ∀ R n : ℚ, (R + δ_s * n) / |1 - α| + 2 / (m + 1) * n =
      (R + (2 * |1 - α| / (m + 1) + δ_s) * n) / |1 - α| from fun R n => by
        field_simp [h1α.ne']; ring, le_div_iff₀ h1α, mul_comm]
  linarith

/-- **Averages at a Group's Own Rate**: when the rounds of a group have different values `val t`,
the group's average forecast still tracks their average, with no grid error. -/
theorem average_recovery {S : (t : ℕ) → (Fin t → Bool) → Finset ι}
    {F r : (t : ℕ) → (Fin t → Bool) → ℚ} (hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1) {m : ℕ}
    {T : ℕ} {h : Fin T → Bool} {i : ι} {A B : ℚ}
    (hnoise : ∑ k, noise S F r m i k T h ^ 2 ≤ asked S i T h * B)
    (hmiss : ∑ k, miss S F m i k T h ^ 2 ≤ asked S i T h * A)
    {α δ_s : ℚ} (hα : α ≠ 1) (val : Fin T → ℚ)
    (hanch : ∀ t ∈ rounds S i T h,
      |r t (before h t) - ((1 - α) * val t + α * F t (before h t))| ≤ δ_s) :
    |∑ t ∈ rounds S i T h, (F t (before h t) - val t)| ≤
      (rate m (asked S i T h) (2 * A + 2 * B) + δ_s * asked S i T h) / |1 - α| := by
  have h1α : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr hα.symm)
  have hsum : ∑ t ∈ rounds S i T h, (r t (before h t) - F t (before h t)) =
      ∑ k, drift S F r m i k T h := by
    simp only [drift, total_eq_sum_rounds]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, tentWeight_sum_one m (hF _ _).1 (hF _ _).2, one_mul]
  have h1 : |∑ t ∈ rounds S i T h, (r t (before h t) - F t (before h t))| ≤
      rate m (asked S i T h) (2 * A + 2 * B) := by
    rw [hsum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (drift_l1_le hnoise hmiss)
  have h2 : |∑ t ∈ rounds S i T h,
      (r t (before h t) - ((1 - α) * val t + α * F t (before h t)))| ≤ δ_s * asked S i T h := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hanch).trans (le_of_eq ?_))
    rw [Finset.sum_const, card_rounds, nsmul_eq_mul, mul_comm]
  rw [le_div_iff₀ h1α, ← abs_mul, Finset.sum_mul]
  have hid : ∑ t ∈ rounds S i T h, (F t (before h t) - val t) * (1 - α) =
      ∑ t ∈ rounds S i T h, (r t (before h t) - ((1 - α) * val t + α * F t (before h t))) -
        ∑ t ∈ rounds S i T h, (r t (before h t) - F t (before h t)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hid]
  linarith [abs_sub (∑ t ∈ rounds S i T h,
    (r t (before h t) - ((1 - α) * val t + α * F t (before h t))))
    (∑ t ∈ rounds S i T h, (r t (before h t) - F t (before h t)))]

variable [Fintype ι]

/-- Twice the noise allowance of `quiet`. -/
private theorem two_mul_quiet_bound (H d : ℚ) : 2 * (H / (4 * d)) = H / (2 * d) := by ring

/-- **Rare Questions, One at a Time**: under the existing forecaster, with probability at least
`1 - ∑ i, δ i`, every question `i` recovers its own value with an error allowance that depends on
how often `i` was asked. The run length enters only through a logarithm, and a question that
matters more can be given a larger share `δ i` of the failure probability.

This sharpens `online_stoch_questions_recover_own_values`, whose allowance grows with the square
root of the whole run. -/
theorem questions_recover_at_own_rate (q : (t : ℕ) → (Fin t → Bool) → ι) (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {v α : ι → ℚ} {δ_s : ℚ} (hα : ∀ i, α i ≠ 1) (hδ_s : 0 ≤ δ_s)
    (hanch : ∀ t h₀ p, 0 ≤ p → p ≤ 1 →
      |Y t h₀ p - ((1 - α (q t h₀)) * v (q t h₀) + α (q t h₀) * p)| ≤ δ_s)
    {δ : ι → ℚ} (hδ : ∀ i, 0 < δ i) (T : ℕ) :
    let S : (t : ℕ) → (Fin t → Bool) → Finset ι := fun t h₀ => {q t h₀}
    let F := perfStochForecast (pick q) m
    let good := quiet S F (fun t h₀ => Y t h₀ (F t h₀)) m δ T
    1 - ∑ i, δ i ≤ ∑ h ∈ good, perfPathProb (pick q) m Y T h ∧
    ∀ h ∈ good, ∀ i, ∑ t ∈ rounds S i T h, |F t (before h t) - v i| ≤
      (rate m (asked S i T h) (6 + harmonic T / (2 * δ i)) + δ_s * asked S i T h) / |1 - α i| +
        2 / (m + 1) * asked S i T h := by
  intro S F good
  have hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1 := perfStochForecast_in_unit (pick q) m
  refine ⟨?_, fun h hh i => ?_⟩
  · simp only [perfPathProb_eq_law]
    exact quiet_prob S hF (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2) m hδ T
  · have hmiss := one_question_miss_le q m i T h
    rw [mul_comm] at hmiss
    have := cone_recovery hF ((Finset.mem_filter.mp hh).2 i) hmiss (le_refl (v i)) (hα i) hδ_s
      fun t ht => by
        have hq : i = q t (before h t) := Finset.mem_singleton.mp (Finset.mem_filter.mp ht).2
        refine ⟨v i, le_rfl, le_rfl, ?_⟩
        have := hanch t (before h t) (F t (before h t)) (hF _ _).1 (hF _ _).2
        rwa [← hq] at this
    simp only [distToInterval_self, two_mul_quiet_bound] at this
    norm_num at this ⊢
    exact this

/-- **Rare Groups That Overlap Others**: with the own-count forecaster the same holds for groups
that may be active together, each with its own interval of values. A group with a higher priority
gets a smaller allowance, at the expense of the others. -/
theorem groups_recover_at_own_rate {prio : ι → ℚ} (hprio : ∀ i, 0 < prio i)
    (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {lo hi α : ι → ℚ} {δ_s : ℚ} (hv : ∀ i, lo i ≤ hi i) (hα : ∀ i, α i ≠ 1) (hδ_s : 0 ≤ δ_s)
    (hanch : ∀ t h₀, ∀ i ∈ S t h₀, ∀ p, 0 ≤ p → p ≤ 1 →
      ∃ v, lo i ≤ v ∧ v ≤ hi i ∧ |Y t h₀ p - ((1 - α i) * v + α i * p)| ≤ δ_s)
    {δ : ι → ℚ} (hδ : ∀ i, 0 < δ i) (T : ℕ) :
    let F := ownForecast prio S m
    let r : (t : ℕ) → (Fin t → Bool) → ℚ := fun t h₀ => Y t h₀ (F t h₀)
    let good := quiet S F r m δ T
    1 - ∑ i, δ i ≤ ∑ h ∈ good, law r T h ∧
    ∀ h ∈ good, ∀ i, ∑ t ∈ rounds S i T h, distToInterval (lo i) (hi i) (F t (before h t)) ≤
      (rate m (asked S i T h) (2 * ((2 + ∑ j, prio j) * harmonic T / prio i) +
        harmonic T / (2 * δ i)) + δ_s * asked S i T h) / |1 - α i| +
          2 / (m + 1) * asked S i T h := by
  intro F r good
  have hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1 := ownForecast_in_unit prio S m
  exact ⟨quiet_prob S hF (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2) m hδ T,
    fun h hh i => two_mul_quiet_bound (harmonic T) (δ i) ▸ cone_recovery hF
      ((Finset.mem_filter.mp hh).2 i) (own_miss_le hprio S m
        (fun _ _ => Or.inr (Finset.subset_univ _)) (Finset.mem_univ i) T h) (hv i) (hα i) hδ_s
      fun t ht => hanch t _ i (Finset.mem_filter.mp ht).2 _ (hF _ _).1 (hF _ _).2⟩

/-- **After a Certified Split, Rareness Costs Only the New Distinctions (`ℚ`-exact)**: a helper
splits the learner's concepts under a `ConceptSplitCertificate` and then asks about one new concept
`q t h` per round, seeing yes/no answers. The own-count forecaster tracks every new concept and, as
an overlapping group, every old concept whose parts are being asked about. An old concept has
priority `1`, and its parts share one unit of priority. With probability at least `1 - ∑ x, δ x`:
1. each new concept `z'` recovers its own value at a rate set by how often `z'` was asked, and
2. the average forecast over each old concept `z` honours the original commitments at a rate set by
   how often any part of `z` was asked. The number of parts does not enter, and neither do the
   other concepts.

The second bound also charges the mismatch between how often the parts were asked and the weights
in the certificate. Asking in proportion to the weights makes that term zero. -/
theorem certified_split_learns_at_own_rates {Ω Z Z' : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype Z'] [DecidableEq Z']
    {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z} {C : DiffBounds Z ℚ} {C' : DiffBounds Z' ℚ}
    {ε_ret : ℚ} {w : Z → ℚ} {w' : Z' → ℚ}
    (hcert : ConceptSplitCertificate φ φ' π C C' ε_ret w w')
    {v' : Z' → ℚ} (hv' : C'.Allows v') (hunit : ∀ z', |v' z'| ≤ 1)
    (q : (t : ℕ) → (Fin t → Bool) → Z') (m : ℕ) {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {α : Z → ℚ} {δ_s : ℚ} (hα : ∀ z, α z ≠ 1) (hδ_s : 0 ≤ δ_s)
    (hanch : ∀ t h₀ p, 0 ≤ p → p ≤ 1 →
      |Y t h₀ p - ((1 - α (π (q t h₀))) * v' (q t h₀) + α (π (q t h₀)) * p)| ≤ δ_s)
    {δ : Z ⊕ Z' → ℚ} (hδ : ∀ x, 0 < δ x) (T : ℕ) :
    let S : (t : ℕ) → (Fin t → Bool) → Finset (Z ⊕ Z') :=
      fun t h₀ => {Sum.inl (π (q t h₀)), Sum.inr (q t h₀)}
    let parts : Z → ℚ := fun z => (Finset.univ.filter fun z' => π z' = z).card
    let F := ownForecast (Sum.elim (fun _ => 1) fun z' => 1 / parts (π z')) S m
    let r : (t : ℕ) → (Fin t → Bool) → ℚ := fun t h₀ => Y t h₀ (F t h₀)
    let good := quiet S F r m δ T
    1 - ∑ x, δ x ≤ ∑ h ∈ good, law r T h ∧
    ∀ h ∈ good,
      let n : Z ⊕ Z' → ℚ := fun x => asked S x T h
      (∀ z', ∑ t ∈ rounds S (Sum.inr z') T h, |F t (before h t) - v' z'| ≤
        (rate m (asked S (Sum.inr z') T h)
            (8 * parts (π z') * harmonic T + harmonic T / (2 * δ (Sum.inr z'))) +
          δ_s * n (Sum.inr z')) / |1 - α (π z')| + 2 / (m + 1) * n (Sum.inr z')) ∧
      ∃ v : Z → ℚ, C.Allows v ∧ ∀ z, 0 < n (Sum.inl z) →
        |(∑ t ∈ rounds S (Sum.inl z) T h, F t (before h t)) / n (Sum.inl z) - v z| ≤
          ε_ret + ∑ z' ∈ Finset.univ.filter (fun z' => π z' = z),
              |n (Sum.inr z') / n (Sum.inl z) - w' z' / w z| +
            (rate m (asked S (Sum.inl z) T h)
              (8 * harmonic T + harmonic T / (2 * δ (Sum.inl z))) / n (Sum.inl z) + δ_s) /
                |1 - α z| := by
  intro S parts F r good
  set prio : Z ⊕ Z' → ℚ := Sum.elim (fun _ => 1) fun z' => 1 / parts (π z') with hprio
  have hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1 := ownForecast_in_unit prio S m
  have hparts : ∀ z', 0 < parts (π z') := fun z' =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ z', rfl⟩⟩)
  have hpos : ∀ x, 0 < prio x := by
    rintro (z | z')
    · exact zero_lt_one
    · exact one_div_pos.mpr (hparts z')
  -- The family of an old concept: itself and its parts.
  let fam : Z → Finset (Z ⊕ Z') := fun z => Finset.univ.filter fun x => Sum.elim id π x = z
  have hfam : ∀ z t h₀, Disjoint (S t h₀) (fam z) ∨ S t h₀ ⊆ fam z := fun z t h₀ => by
    by_cases hz : π (q t h₀) = z
    · right
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [fam, hz]
      · rw [Finset.mem_singleton.mp hx]
        simp [fam, hz]
    · left
      rw [Finset.disjoint_left]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [fam, hz]
      · rw [Finset.mem_singleton.mp hx]
        simp [fam, hz]
  have hsum : ∀ z, ∑ x ∈ fam z, prio x ≤ 2 := fun z => by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have h1 : ∑ z₁ : Z, (if Sum.elim id π (Sum.inl z₁) = z then prio (Sum.inl z₁) else 0) = 1 := by
      simp [prio]
    have h2 : ∑ z' : Z', (if Sum.elim id π (Sum.inr z') = z then prio (Sum.inr z') else 0) ≤ 1 := by
      rw [← Finset.sum_filter]
      simp only [Sum.elim_inr]
      rw [Finset.sum_congr rfl fun z' hz' => show prio (Sum.inr z') = 1 / parts z by
        simp only [prio, Sum.elim_inr, (Finset.mem_filter.mp hz').2], Finset.sum_const,
        nsmul_eq_mul, mul_one_div]
      exact div_self_le_one _
    linarith
  have hH : 0 ≤ harmonic T := by
    have := harmonic_mono (Nat.zero_le T)
    simpa using this
  have hmiss : ∀ (x : Z ⊕ Z') (h : Fin T → Bool), ∑ k, miss S F m x k T h ^ 2 ≤
      asked S x T h * (4 * harmonic T / prio x) := fun x h => by
    refine (own_miss_le hpos S m (hfam (Sum.elim id π x))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) T h).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (hpos x).le) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right (by linarith [hsum (Sum.elim id π x)]) hH
  refine ⟨quiet_prob S hF (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2) m hδ T,
    fun h hh => ?_⟩
  intro n
  have hinr : ∀ {z' : Z'} {t : Fin T}, t ∈ rounds S (Sum.inr z') T h ↔ q t (before h t) = z' :=
    fun {z' t} => by simp [rounds, S, eq_comm]
  have hinl : ∀ {z : Z} {t : Fin T}, t ∈ rounds S (Sum.inl z) T h ↔ π (q t (before h t)) = z :=
    fun {z t} => by simp [rounds, S, eq_comm]
  refine ⟨fun z' => ?_, ?_⟩
  · have hA : 2 * (4 * harmonic T / prio (Sum.inr z')) = 8 * parts (π z') * harmonic T := by
      simp only [prio, Sum.elim_inr, div_div_eq_mul_div, div_one]
      ring
    have := cone_recovery hF ((Finset.mem_filter.mp hh).2 (Sum.inr z')) (hmiss _ h)
      (le_refl (v' z')) (hα (π z')) hδ_s fun t ht => by
        refine ⟨v' z', le_rfl, le_rfl, ?_⟩
        have := hanch t (before h t) (F t (before h t)) (hF _ _).1 (hF _ _).2
        rwa [hinr.mp ht] at this
    simp only [distToInterval_self, two_mul_quiet_bound] at this
    rwa [hA] at this
  · obtain ⟨v, hv, hclose⟩ := hcert.binds v' hv'
    refine ⟨v, hv, fun z hz => ?_⟩
    set fib : Finset Z' := Finset.univ.filter fun z' => π z' = z with hfib
    have havg := average_recovery hF ((Finset.mem_filter.mp hh).2 (Sum.inl z)) (hmiss _ h) (hα z)
      (fun t => v' (q t (before h t))) fun t ht => by
        have := hanch t (before h t) (F t (before h t)) (hF _ _).1 (hF _ _).2
        rwa [hinl.mp ht] at this
    rw [two_mul_quiet_bound, show 2 * (4 * harmonic T / prio (Sum.inl z)) = 8 * harmonic T by
      simp only [prio, Sum.elim_inl, div_one]
      ring] at havg
    have hval : ∑ t ∈ rounds S (Sum.inl z) T h, v' (q t (before h t)) =
        ∑ z' ∈ fib, n (Sum.inr z') * v' z' := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := rounds S (Sum.inl z) T h) (t := fib)
        (g := fun t : Fin T => q t (before h t))
        (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinl.mp ht⟩)]
      refine Finset.sum_congr rfl fun z' hz' => ?_
      have hset : (rounds S (Sum.inl z) T h).filter (fun t : Fin T => q t (before h t) = z') =
          rounds S (Sum.inr z') T h := by
        ext t
        rw [Finset.mem_filter, hinl, hinr]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp hz').2, h⟩⟩
      rw [hset, Finset.sum_congr rfl fun t ht => by rw [hinr.mp ht], Finset.sum_const,
        card_rounds, nsmul_eq_mul]
    have hmix : |(∑ z' ∈ fib, n (Sum.inr z') * v' z') / n (Sum.inl z) - fiberAvg π w' v' z| ≤
        ∑ z' ∈ fib, |n (Sum.inr z') / n (Sum.inl z) - w' z' / w z| := by
      rw [fiberAvg, hcert.conserves z, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z' _ => ?_)
      rw [show n (Sum.inr z') * v' z' / n (Sum.inl z) - w' z' * v' z' / w z =
        (n (Sum.inr z') / n (Sum.inl z) - w' z' / w z) * v' z' by ring, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hunit z')
    have hdiff : |(∑ t ∈ rounds S (Sum.inl z) T h, F t (before h t)) / n (Sum.inl z) -
        (∑ z' ∈ fib, n (Sum.inr z') * v' z') / n (Sum.inl z)| ≤
          (rate m (asked S (Sum.inl z) T h)
            (8 * harmonic T + harmonic T / (2 * δ (Sum.inl z))) / n (Sum.inl z) + δ_s) /
              |1 - α z| := by
      rw [← hval, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hz, div_le_iff₀ hz]
      have hscale : ∀ R s a c : ℚ, c ≠ 0 → (R + s * c) / a = (R / c + s) / a * c :=
        fun R s a c hc => by rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hc]
      exact havg.trans (le_of_eq (hscale _ _ _ _ hz.ne'))
    have h1 := abs_sub_le
      ((∑ t ∈ rounds S (Sum.inl z) T h, F t (before h t)) / n (Sum.inl z))
      ((∑ z' ∈ fib, n (Sum.inr z') * v' z') / n (Sum.inl z)) (v z)
    have h2 := abs_sub_le ((∑ z' ∈ fib, n (Sum.inr z') * v' z') / n (Sum.inl z))
      (fiberAvg π w' v' z) (v z)
    linarith [hclose z]

end Recovery

/-! ## §4. What rareness costs, at least -/

section LowerBound

private theorem law_half (n : ℕ) (h : Fin n → Bool) : law (fun _ _ => 1 / 2) n h = (1 / 2) ^ n := by
  induction n with
  | zero => simp [law]
  | succ n ih =>
    simp only [law, ih, pow_succ]
    split_ifs <;> norm_num

private theorem sum_law_sq (v : ℕ → ℚ) (n : ℕ) :
    ∑ h, law (fun t _ => v t) n h ^ 2 = ∏ t ∈ Finset.range n, (v t ^ 2 + (1 - v t) ^ 2) := by
  induction n with
  | zero => simp [law]
  | succ n ih =>
    rw [sum_fin_succ_eq_sum_snoc, Finset.prod_range_succ, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₀ _ => ?_
    rw [Fintype.sum_bool, law_snoc, law_snoc]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

private theorem prod_mul_one_sub_le {x : ℕ → ℚ} (hx : ∀ k, 0 ≤ x k) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 + x k)) * (1 - ∑ k ∈ Finset.range n, x k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hP : 0 ≤ ∏ k ∈ Finset.range n, (1 + x k) :=
      Finset.prod_nonneg fun k _ => by linarith [hx k]
    have hS : 0 ≤ ∑ k ∈ Finset.range n, x k := Finset.sum_nonneg fun k _ => hx k
    have h1 : (1 + x n) * (1 - (∑ k ∈ Finset.range n, x k + x n)) ≤
        1 - ∑ k ∈ Finset.range n, x k := by nlinarith [mul_nonneg hS (hx n), sq_nonneg (x n)]
    calc _ = (∏ k ∈ Finset.range n, (1 + x k)) *
          ((1 + x n) * (1 - (∑ k ∈ Finset.range n, x k + x n))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h1 hP).trans ih

/-- **Small Changes Cannot Be Spotted**: compare answers whose chances all equal `1 / 2` with
answers whose `t`-th chance is `1 / 2 + ε t`. If `40 * ∑ t, ε t ^ 2 ≤ 1`, no estimate `f`, however
computed, can reliably be near `x` in the first case and near `x + Δ` in the second. In one of the
two it is off by at least `Δ / 2` with probability at least `1 / 3`. -/
theorem no_estimate_spots_change (n : ℕ) (ε : ℕ → ℚ) (hε : ∀ k < n, 0 ≤ ε k ∧ ε k ≤ 1 / 2)
    (hn : 40 * ∑ k ∈ Finset.range n, ε k ^ 2 ≤ 1) {x Δ : ℚ}
    (f : (Fin n → Bool) → ℚ) :
    1 / 3 ≤ ∑ h ∈ Finset.univ.filter (fun h => Δ / 2 ≤ |f h - x|),
      law (fun _ _ => 1 / 2) n h ∨
    1 / 3 ≤ ∑ h ∈ Finset.univ.filter (fun h => Δ / 2 ≤ |f h - (x + Δ)|),
      law (fun t _ => 1 / 2 + ε t) n h := by
  set P : (Fin n → Bool) → ℚ := law (fun _ _ => 1 / 2) n with hP
  set Q : (Fin n → Bool) → ℚ := law (fun t _ => 1 / 2 + ε t) n with hQ
  set A : Finset (Fin n → Bool) := Finset.univ.filter fun h => Δ / 2 ≤ |f h - x| with hA
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hQ0 : ∀ h, 0 ≤ Q h := by
    have : ∀ m ≤ n, ∀ h : Fin m → Bool, 0 ≤ law (fun t _ => 1 / 2 + ε t) m h := fun m hm => by
      induction m with
      | zero => exact fun _ => zero_le_one
      | succ m ih =>
        intro h
        have := hε m hm
        refine mul_nonneg (ih (Nat.le_of_succ_le hm) _) ?_
        split_ifs <;> linarith [this.1, this.2]
    exact this n le_rfl
  have hrest : ∑ h ∈ Finset.univ.filter (fun h => ¬ Δ / 2 ≤ |f h - x|), Q h ≤
      ∑ h ∈ Finset.univ.filter (fun h => Δ / 2 ≤ |f h - (x + Δ)|), Q h := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ => hQ0 h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hlt := abs_lt.mp (not_le.mp (Finset.mem_filter.mp hh).2)
    rw [le_abs]
    right
    linarith [hlt.2]
  have hQA := rat_complement_prob (law_sum_one (fun t _ => 1 / 2 + ε t) n)
    (fun h => Δ / 2 ≤ |f h - x|)
  have hgap : 1 / 3 < ∑ h ∈ A, (Q h - P h) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have htwo : (2 : ℚ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  set R : ℚ := ∏ t ∈ Finset.range n, (1 + 4 * ε t ^ 2) with hR
  have hsq : ∑ h, (Q h - P h) ^ 2 = (1 / 2) ^ n * R - (1 / 2) ^ n := by
    have hPh : ∀ h, P h = (1 / 2) ^ n := law_half n
    have h3 : ∑ h, Q h ^ 2 = (1 / 2) ^ n * R := by
      rw [hQ, sum_law_sq, hR, ← Finset.card_range n, ← Finset.prod_const, Finset.card_range,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ => by ring
    have h4 : ∑ h, Q h = 1 := law_sum_one _ n
    calc ∑ h, (Q h - P h) ^ 2
        = ∑ h, (Q h ^ 2 - 2 * (1 / 2) ^ n * Q h + ((1 / 2) ^ n) ^ 2) :=
          Finset.sum_congr rfl fun h _ => by rw [hPh]; ring
      _ = (1 / 2) ^ n * R - 2 * (1 / 2) ^ n * 1 + 2 ^ n * ((1 / 2) ^ n) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h3, h4,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ = _ := by linear_combination (1 / 2 : ℚ) ^ n * htwo
  have hcs : (∑ h ∈ A, (Q h - P h)) ^ 2 ≤ R - 1 := by
    have hcard : (A.card : ℚ) ≤ 2 ^ n := by
      have := Finset.card_le_univ A
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this
    calc (∑ h ∈ A, (Q h - P h)) ^ 2 ≤ A.card * ∑ h ∈ A, (Q h - P h) ^ 2 :=
          sq_sum_le_card_mul_sum_sq A _
      _ ≤ 2 ^ n * ∑ h, (Q h - P h) ^ 2 := mul_le_mul hcard
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = R - 1 := by rw [hsq]; linear_combination (R - 1) * htwo
  have hR9 : R ≤ 10 / 9 := by
    have h5 := prod_mul_one_sub_le (x := fun t => 4 * ε t ^ 2) (fun t => by positivity) n
    rw [← Finset.mul_sum] at h5
    have h6 : 0 ≤ R := Finset.prod_nonneg fun t _ => by positivity
    nlinarith
  nlinarith

/-- **No Method Beats the Own-Count Rate**: from `n` yes/no answers no estimate, however computed,
can reliably tell a value of `1 / 2` from `1 / 2 + ε` once `40 * n * ε ^ 2 ≤ 1`. For one of the two
values it is off by at least `ε / 2` with probability at least `1 / 3`. -/
theorem no_estimate_beats_own_count (n : ℕ) {ε : ℚ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hn : 40 * n * ε ^ 2 ≤ 1) (f : (Fin n → Bool) → ℚ) :
    1 / 3 ≤ ∑ h ∈ Finset.univ.filter (fun h => ε / 2 ≤ |f h - 1 / 2|),
      law (fun _ _ => 1 / 2) n h ∨
    1 / 3 ≤ ∑ h ∈ Finset.univ.filter (fun h => ε / 2 ≤ |f h - (1 / 2 + ε)|),
      law (fun _ _ => 1 / 2 + ε) n h :=
  no_estimate_spots_change n (fun _ => ε) (fun _ _ => ⟨hε.le, hε1⟩)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith) f

end LowerBound

end Rati.Values.RareQuestions
