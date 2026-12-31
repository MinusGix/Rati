/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.DriftingValues

/-!
# How Many Questions the Parts of a Concept Need

Splitting a concept into `k` parts leaves the same questions to be shared among more values. This
file says what that costs, for every way of choosing the questions and every way of estimating.

## Results

* **`no_questioning_learns_all_parts`**: some part must be asked rarely on average, and for that
  part a rise and a fall look alike.
* **`learning_parts_needs`**: learning every part to within `η`, with failure probability below
  `1 / 6`, takes more than `k / (14 * η ^ 2)` questions. For the expected squared error `SplitCost`
  finds the cost of a split exactly, to first order.
* **`drifting_parts_limit`**: if parts may drift by `v` per round and `k * v ≥ 8 * ε ^ 3`, no method
  keeps the root mean square error of every part below `ε`, however long it has been asking.
  `drifting_parts_missed` is a version for failure probabilities.
* **`rotation_follows`**: asking the parts in turn does keep every part within `ε` at every moment,
  up to a term that dies out, if `k * v ≤ 3 * ε ^ 3 / (2 * gain ^ 2)`.

So for values that stay put a finer split takes longer, while for values that drift there is a
limit to how fine a split can be followed at all. For `gain = 1` the two thresholds for `k * v`
differ by a factor `16 / 3`, and the errors they give by less than `2`.

## The argument for the limits

Compare a part that has risen with the same part having fallen by as much. The product of the two
laws of the answers is the square of the law of fair coins, less a little for every question about
that part (`overlap_ge`). So if few questions were about it, the two laws overlap, and no estimate
can be close to both values.
-/

namespace Rati.Values.QuestionBudget

open scoped BigOperators
open Rati.LogicalInduction.BanditDefensiveLI Rati.LogicalInduction.ContextualBanditLI
open Rati.LogicalInduction.OnlineCalibration Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues

/-! ## §1. What a budget of questions cannot do -/

section Limit

variable {ι : Type*} [DecidableEq ι]

/-- Chances of a yes when only part `j` differs from `1 / 2`: it is `σ t` higher when asked at round
`t`. -/
def raised (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (j : ι) (t : ℕ) (h₀ : Fin t → Bool) : ℚ :=
  1 / 2 + if q t h₀ = j then σ t else 0

private theorem law_raised_nonneg (q : (t : ℕ) → (Fin t → Bool) → ι) {σ : ℕ → ℚ} (j : ι) {T : ℕ}
    (hσ : ∀ t < T, |σ t| ≤ 1 / 2) (h : Fin T → Bool) : 0 ≤ law (raised q σ j) T h := by
  induction T with
  | zero => exact zero_le_one
  | succ T ih =>
    have hs := abs_le.mp (hσ T T.lt_succ_self)
    refine mul_nonneg (ih (fun t ht => hσ t (ht.trans T.lt_succ_self)) _) ?_
    unfold raised
    split_ifs <;> linarith [hs.1, hs.2]

/-- How far one question goes towards telling a chance `1 / 2 + x` from `1 / 2 - x`. -/
def telling (x : ℚ) : ℚ := 2 * x ^ 2 * (1 + 4 * x ^ 2)

private theorem telling_nonneg (x : ℚ) : 0 ≤ telling x := by unfold telling; positivity

/-- What the questions about part `j` tell about it. -/
private def told (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (j : ι) (T : ℕ)
    (h : Fin T → Bool) : ℚ := total (one q) j (fun t _ _ => telling (σ t)) T h

private theorem told_nonneg (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (j : ι) (T : ℕ)
    (h : Fin T → Bool) : 0 ≤ told q σ j T h := by
  rw [told, total_eq_sum_rounds]
  exact Finset.sum_nonneg fun _ _ => telling_nonneg _

/-- The laws for a raised and a lowered part `j` overlap as long as little is told about `j`. -/
private theorem overlap_ge (q : (t : ℕ) → (Fin t → Bool) → ι) {σ : ℕ → ℚ} (j : ι) {T : ℕ}
    (hσ : ∀ t < T, |σ t| ≤ 1 / 2) (h : Fin T → Bool) (hh : told q σ j T h ≤ 1) :
    ((1 / 2) ^ T * (1 - told q σ j T h)) ^ 2 ≤
      law (raised q σ j) T h * law (raised q (fun t => -σ t) j) T h := by
  induction T with
  | zero => simp [told, total, adaptQueryMartSum, law]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    set P := law (raised q σ j) T h₀ with hP
    set Q := law (raised q (fun t => -σ t) j) T h₀ with hQ
    set S := told q σ j T h₀ with hS
    have hS0 : 0 ≤ S := told_nonneg q σ j T h₀
    have hsnoc : told q σ j (T + 1) (Fin.snoc h₀ b) =
        S + if j ∈ one q T h₀ then telling (σ T) else 0 := total_snoc _ _ _ _ _ _
    rw [hsnoc] at hh ⊢
    rw [law_snoc, law_snoc, ← hP, ← hQ, pow_succ]
    by_cases hq : q T h₀ = j
    · have hmem : j ∈ one q T h₀ := Finset.mem_singleton.mpr hq.symm
      rw [ite_eq_left hmem] at hh ⊢
      set x := σ T with hx
      have hx2 : x ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg x) (hσ T T.lt_succ_self) 2
        rw [sq_abs] at this
        norm_num at this ⊢
        exact this
      have hL0 := telling_nonneg x
      have hrec := ih (fun t ht => hσ t (ht.trans T.lt_succ_self)) h₀ (by linarith)
      have hfac : (if b = true then raised q σ j T h₀ else 1 - raised q σ j T h₀) *
          (if b = true then raised q (fun t => -σ t) j T h₀
            else 1 - raised q (fun t => -σ t) j T h₀) = (1 - 4 * x ^ 2) / 4 := by
        simp only [raised, ite_eq_left hq, ← hx]
        cases b <;> simp <;> ring
      have hone : (1 - (S + telling x)) ^ 2 ≤ (1 - S) ^ 2 * (1 - 4 * x ^ 2) := by
        have h1 : 1 - (S + telling x) ≤ (1 - S) * (1 - telling x) := by
          nlinarith [mul_nonneg hS0 hL0]
        have h2 : (1 - telling x) ^ 2 ≤ 1 - 4 * x ^ 2 := by
          have h3 : 1 - 4 * x ^ 2 - (1 - telling x) ^ 2 =
              4 * x ^ 4 * (1 - 4 * x ^ 2) * (3 + 4 * x ^ 2) := by
            unfold telling
            ring
          have h4 : 0 ≤ 4 * x ^ 4 * (1 - 4 * x ^ 2) * (3 + 4 * x ^ 2) := by
            have : 0 ≤ 1 - 4 * x ^ 2 := by linarith
            positivity
          linarith
        calc _ ≤ ((1 - S) * (1 - telling x)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
          _ = (1 - S) ^ 2 * (1 - telling x) ^ 2 := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      calc _ = ((1 / 2) ^ T) ^ 2 * (1 - (S + telling x)) ^ 2 / 4 := by ring
        _ ≤ ((1 / 2) ^ T) ^ 2 * ((1 - S) ^ 2 * (1 - 4 * x ^ 2)) / 4 := by gcongr
        _ = ((1 / 2) ^ T * (1 - S)) ^ 2 * ((1 - 4 * x ^ 2) / 4) := by ring
        _ ≤ P * Q * ((1 - 4 * x ^ 2) / 4) :=
            mul_le_mul_of_nonneg_right hrec (by linarith)
        _ = _ := by rw [← hfac]; ring
    · have hne : j ∉ one q T h₀ := fun h => hq (Finset.mem_singleton.mp h).symm
      rw [ite_eq_right hne, add_zero] at hh ⊢
      have hrec := ih (fun t ht => hσ t (ht.trans T.lt_succ_self)) h₀ hh
      have hfac : (if b = true then raised q σ j T h₀ else 1 - raised q σ j T h₀) *
          (if b = true then raised q (fun t => -σ t) j T h₀
            else 1 - raised q (fun t => -σ t) j T h₀) = 1 / 4 := by
        simp only [raised, ite_eq_right hq]
        cases b <;> norm_num
      calc _ = ((1 / 2) ^ T * (1 - S)) ^ 2 * (1 / 4) := by ring
        _ ≤ P * Q * (1 / 4) := by gcongr
        _ = _ := by rw [← hfac]; ring

variable [Fintype ι]

private theorem sum_told (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (T : ℕ)
    (h : Fin T → Bool) : ∑ j, told q σ j T h = ∑ t ∈ Finset.range T, telling (σ t) := by
  induction T with
  | zero => simp [told, total, adaptQueryMartSum]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    have hsnoc : ∀ j, told q σ j (T + 1) (Fin.snoc h₀ b) =
        told q σ j T h₀ + if j ∈ one q T h₀ then telling (σ T) else 0 := fun j =>
      total_snoc _ _ _ _ _ _
    simp only [hsnoc, Finset.sum_add_distrib, ih, Finset.sum_range_succ]
    simp [one]

/-- For some part, being raised and being lowered look alike. -/
private theorem some_part_unseen [Nonempty ι] (q : (t : ℕ) → (Fin t → Bool) → ι) {σ : ℕ → ℚ}
    {T : ℕ} (hσ : ∀ t < T, |σ t| ≤ 1 / 2) {m : ℚ} (hm1 : m ≤ 1)
    (hm : ∑ t ∈ Finset.range T, telling (σ t) ≤ Fintype.card ι * m) :
    ∃ j, (1 - m) ^ 2 / 2 ≤ ∑ h, law (raised q σ j) T h * law (raised q (fun t => -σ t) j) T h /
      (law (raised q σ j) T h + law (raised q (fun t => -σ t) j) T h) := by
  have hcoin : ∑ _h : Fin T → Bool, (1 / 2 : ℚ) ^ T = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset ι),
      ∑ h, (1 / 2) ^ T * told q σ j T h ≤ m := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) hm
    calc _ = ∑ h : Fin T → Bool, (1 / 2 : ℚ) ^ T * ∑ t ∈ Finset.range T, telling (σ t) :=
          Finset.sum_congr rfl fun h _ => by rw [← Finset.mul_sum, sum_told]
      _ = _ := by rw [← Finset.sum_mul, hcoin, one_mul]
  refine ⟨j, ?_⟩
  have hσ' : ∀ t < T, |-σ t| ≤ 1 / 2 := fun t ht => by rw [abs_neg]; exact hσ t ht
  set P := law (raised q σ j) T with hP
  set Q := law (raised q (fun t => -σ t) j) T with hQ
  have hP0 : ∀ h, 0 ≤ P h := law_raised_nonneg q j hσ
  have hQ0 : ∀ h, 0 ≤ Q h := law_raised_nonneg q j hσ'
  set μ := (1 - m) / 2 with hμ
  have hμ0 : 0 ≤ μ := by linarith
  have hpoint : ∀ h, 2 * μ * ((1 / 2) ^ T * (1 - told q σ j T h)) - μ ^ 2 * (P h + Q h) ≤
      P h * Q h / (P h + Q h) := fun h => by
    set z := (1 / 2) ^ T * (1 - told q σ j T h) with hz
    have hPQ : 0 ≤ P h * Q h / (P h + Q h) :=
      div_nonneg (mul_nonneg (hP0 h) (hQ0 h)) (add_nonneg (hP0 h) (hQ0 h))
    have hsq : 0 ≤ μ ^ 2 * (P h + Q h) := mul_nonneg (sq_nonneg _) (add_nonneg (hP0 h) (hQ0 h))
    rcases le_total (told q σ j T h) 1 with h1 | h1
    · have hov : z ^ 2 ≤ P h * Q h := overlap_ge q j hσ h h1
      rcases (add_nonneg (hP0 h) (hQ0 h)).eq_or_lt with h0 | h0
      · have hz0 : z = 0 := by
          have : P h = 0 := by linarith [hP0 h, hQ0 h]
          rw [this, zero_mul] at hov
          exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hov (sq_nonneg z))
        rw [hz0]
        linarith
      · rw [le_div_iff₀ h0]
        nlinarith [sq_nonneg (z - μ * (P h + Q h))]
    · have hz0 : z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      nlinarith [mul_nonneg hμ0 (neg_nonneg.mpr hz0)]
  refine le_trans ?_ (Finset.sum_le_sum fun h _ => hpoint h)
  have hsum : ∑ h, (2 * μ * ((1 / 2) ^ T * (1 - told q σ j T h)) - μ ^ 2 * (P h + Q h)) =
      2 * μ * (1 - ∑ h, (1 / 2) ^ T * told q σ j T h) - μ ^ 2 * (1 + 1) := by
    have h1 : ∑ h, P h = 1 := law_sum_one _ T
    have h2 : ∑ h, Q h = 1 := law_sum_one _ T
    have h3 : ∑ h, (1 / 2 : ℚ) ^ T * (1 - told q σ j T h) =
        1 - ∑ h, (1 / 2) ^ T * told q σ j T h := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hcoin]
    have h4 : ∑ h, (P h + Q h) = 1 + 1 := by rw [Finset.sum_add_distrib, h1, h2]
    rw [← h3, ← h4, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hj hμ0
  rw [hμ] at this ⊢
  nlinarith

/-- **No Questioning Learns All Parts**: `T` yes/no questions are asked about the parts `ι` of a
concept, each chosen freely from the answers so far. All answers are fair coin flips, except that
those about one part `j` have a chance raised by `σ t`, or else lowered by `σ t`. If `telling (σ t)`
adds up to at most `m` per part, then for some part `j` nobody can tell well which of the two is
the case. Let the values to be estimated be `1 / 2 + η` and `1 / 2 - η`. For any estimates `f`, in
one of the two cases
1. the expected squared error is at least `(1 - m) ^ 2 * η ^ 2`, and in one of them
2. the error is at least `η` with probability at least `(1 - m) ^ 2 / 4`. -/
theorem no_questioning_learns_all_parts [Nonempty ι] (q : (t : ℕ) → (Fin t → Bool) → ι)
    {σ : ℕ → ℚ} {T : ℕ} (hσ : ∀ t < T, |σ t| ≤ 1 / 2) {m : ℚ} (hm1 : m ≤ 1)
    (hm : ∑ t ∈ Finset.range T, telling (σ t) ≤ Fintype.card ι * m) (η : ℚ)
    (f : (Fin T → Bool) → ι → ℚ) :
    ∃ j, ((1 - m) ^ 2 * η ^ 2 ≤ ∑ h, law (raised q σ j) T h * (f h j - (1 / 2 + η)) ^ 2 ∨
        (1 - m) ^ 2 * η ^ 2 ≤
          ∑ h, law (raised q (fun t => -σ t) j) T h * (f h j - (1 / 2 - η)) ^ 2) ∧
      ((1 - m) ^ 2 / 4 ≤ ∑ h ∈ Finset.univ.filter (fun h => η ≤ |f h j - (1 / 2 + η)|),
          law (raised q σ j) T h ∨
        (1 - m) ^ 2 / 4 ≤ ∑ h ∈ Finset.univ.filter (fun h => η ≤ |f h j - (1 / 2 - η)|),
          law (raised q (fun t => -σ t) j) T h) := by
  obtain ⟨j, hj⟩ := some_part_unseen q hσ hm1 hm
  have hσ' : ∀ t < T, |-σ t| ≤ 1 / 2 := fun t ht => by rw [abs_neg]; exact hσ t ht
  set P := law (raised q σ j) T with hP
  set Q := law (raised q (fun t => -σ t) j) T with hQ
  have hP0 : ∀ h, 0 ≤ P h := law_raised_nonneg q j hσ
  have hQ0 : ∀ h, 0 ≤ Q h := law_raised_nonneg q j hσ'
  refine ⟨j, ?_, ?_⟩
  · have hpoint : ∀ h, 4 * η ^ 2 * (P h * Q h / (P h + Q h)) ≤
        P h * (f h j - (1 / 2 + η)) ^ 2 + Q h * (f h j - (1 / 2 - η)) ^ 2 := fun h => by
      rcases (add_nonneg (hP0 h) (hQ0 h)).eq_or_lt with h0 | h0
      · rw [← h0, div_zero, mul_zero]
        exact add_nonneg (mul_nonneg (hP0 h) (sq_nonneg _)) (mul_nonneg (hQ0 h) (sq_nonneg _))
      · rw [mul_div_assoc', div_le_iff₀ h0]
        nlinarith [sq_nonneg (P h * (f h j - (1 / 2 + η)) + Q h * (f h j - (1 / 2 - η)))]
    have h1 := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hpoint h
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 4 * η ^ 2)]
  · have hpoint : ∀ h, P h * Q h / (P h + Q h) ≤
        (if η ≤ |f h j - (1 / 2 + η)| then P h else 0) +
          if η ≤ |f h j - (1 / 2 - η)| then Q h else 0 := fun h => by
      have hmin : P h * Q h / (P h + Q h) ≤ P h ∧ P h * Q h / (P h + Q h) ≤ Q h := by
        rcases (add_nonneg (hP0 h) (hQ0 h)).eq_or_lt with h0 | h0
        · rw [← h0, div_zero]
          exact ⟨hP0 h, hQ0 h⟩
        · rw [div_le_iff₀ h0, div_le_iff₀ h0]
          exact ⟨by nlinarith [hP0 h, hQ0 h], by nlinarith [hP0 h, hQ0 h]⟩
      by_cases h1 : η ≤ |f h j - (1 / 2 + η)|
      · rw [ite_eq_left h1]
        refine hmin.1.trans (le_add_of_nonneg_right ?_)
        split_ifs
        exacts [hQ0 h, le_rfl]
      · have h2 : η ≤ |f h j - (1 / 2 - η)| := by
          have h3 := (abs_lt.mp (not_le.mp h1)).1
          rw [le_abs]
          left
          linarith
        rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        exact hmin.2
    have h1 := hj.trans (Finset.sum_le_sum fun h _ => hpoint h)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at h1
    by_contra hcon
    push Not at hcon
    linarith

/-- **Learning `k` Parts Reliably Takes `k` Times as Many Questions**: suppose every part is to be
learned to within less than `η`, each with failure probability below `1 / 6`. This takes more than
`k / (14 * η ^ 2)` yes/no questions, where `k` is the number of parts. Choosing the questions
cleverly does not help.

For the expected squared error `SplitCost.split_question_cost` gives the factor `k` exactly, to
first order. -/
theorem learning_parts_needs [Nonempty ι] (q : (t : ℕ) → (Fin t → Bool) → ι) {T : ℕ} {η : ℚ}
    (hη : 0 < η ∧ η ≤ 1 / 4) (hT : T ≤ Fintype.card ι / (14 * η ^ 2))
    (f : (Fin T → Bool) → ι → ℚ) :
    ∃ j, 1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => η ≤ |f h j - (1 / 2 + η)|),
        law (raised q (fun _ => η) j) T h ∨
      1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => η ≤ |f h j - (1 / 2 - η)|),
        law (raised q (fun _ => -η) j) T h := by
  obtain ⟨h0, h1⟩ := hη
  rw [le_div_iff₀ (by positivity)] at hT
  obtain ⟨j, -, hj⟩ := no_questioning_learns_all_parts q (σ := fun _ => η) (T := T) (m := 5 / 28)
    (fun _ _ => by rw [abs_of_pos h0]; linarith) (by norm_num) (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, telling]
      have h2 : η ^ 2 ≤ 1 / 16 := by nlinarith
      have h3 : 2 * η ^ 2 * (1 + 4 * η ^ 2) ≤ 5 / 2 * η ^ 2 := by nlinarith [sq_nonneg η]
      have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℚ) T)
      linarith) η f
  exact ⟨j, hj.imp (le_trans (by norm_num)) (le_trans (by norm_num))⟩

/-- Nothing moves for `s` rounds. After that the value moves away by `w` per round. -/
def drift (s : ℕ) (w : ℚ) (t : ℕ) : ℚ := if t < s then 0 else w * ((t : ℚ) - s + 1)

private theorem drift_told {w : ℚ} (hw : 0 ≤ w) (s W : ℕ) :
    (∀ t < s + W, |drift s w t| ≤ w * W) ∧ ∑ t ∈ Finset.range (s + W), telling (drift s w t) * w ≤
      (1 + 4 * (w * W) ^ 2) / 3 * (w * W * (w * W + w) * (2 * (w * W) + w)) := by
  have hpast : ∀ i, drift s w (s + i) = w * (i + 1) := fun i => by
    rw [drift, ite_eq_right (by omega)]
    push_cast
    ring
  have hsq : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i : ℚ) + 1) ^ 2 =
      (n : ℚ) * (n + 1) * (2 * n + 1) / 6 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  constructor
  · intro t ht
    rcases lt_or_ge t s with hts | hts
    · rw [drift, ite_eq_left hts, abs_zero]
      positivity
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hts
      have hi : (i : ℚ) + 1 ≤ W := by exact_mod_cast (by omega : i + 1 ≤ W)
      rw [hpast, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hi hw
  · rw [Finset.sum_range_add]
    have h0 : ∑ t ∈ Finset.range s, telling (drift s w t) * w = 0 :=
      Finset.sum_eq_zero fun t ht => by
        rw [drift, ite_eq_left (Finset.mem_range.mp ht)]
        simp [telling]
    rw [h0, zero_add]
    calc _ ≤ ∑ i ∈ Finset.range W, 2 * w ^ 3 * (1 + 4 * (w * W) ^ 2) * ((i : ℚ) + 1) ^ 2 :=
          Finset.sum_le_sum fun i hi => by
            have hiW : (i : ℚ) + 1 ≤ W := by exact_mod_cast Finset.mem_range.mp hi
            rw [hpast, telling]
            have h1 : (w * ((i : ℚ) + 1)) ^ 2 ≤ (w * W) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hiW hw) 2
            calc _ = 2 * w ^ 3 * ((i : ℚ) + 1) ^ 2 * (1 + 4 * (w * ((i : ℚ) + 1)) ^ 2) := by ring
              _ ≤ 2 * w ^ 3 * ((i : ℚ) + 1) ^ 2 * (1 + 4 * (w * W) ^ 2) := by gcongr
              _ = _ := by ring
      _ = _ := by
          rw [← Finset.mul_sum, hsq]
          ring

/-- A number of rounds after which a drift of `w` per round has gone just past `D`. -/
private theorem exists_rounds {w D : ℚ} (hw : 0 < w) (hD : 0 ≤ D) :
    ∃ W : ℕ, D ≤ w * W ∧ w * W ≤ D + w := by
  refine ⟨⌈D / w⌉₊, ?_, ?_⟩
  · have := Nat.le_ceil (D / w)
    rw [div_le_iff₀ hw] at this
    linarith
  · have := Nat.ceil_lt_add_one (by positivity : 0 ≤ D / w)
    have h1 := mul_le_mul_of_nonneg_left this.le hw.le
    rwa [mul_add, mul_div_cancel₀ _ hw.ne', mul_one] at h1

private theorem past_le {ε η w c d e : ℚ} (hη0 : 0 ≤ η) (hw0 : 0 ≤ w)
    (hη : η ≤ c * ε) (hw : w ≤ d * ε) (he : 4 * η ^ 2 ≤ e) :
    (1 + 4 * η ^ 2) / 3 * (η * (η + w) * (2 * η + w)) ≤
      (1 + e) / 3 * (c * (c + d) * (2 * c + d)) * ε ^ 3 := by
  have hc : 0 ≤ c * ε := hη0.trans hη
  have hd : 0 ≤ d * ε := hw0.trans hw
  have h1 : η * (η + w) * (2 * η + w) ≤ c * ε * (c * ε + d * ε) * (2 * (c * ε) + d * ε) := by
    gcongr
  calc _ ≤ (1 + e) / 3 * (c * ε * (c * ε + d * ε) * (2 * (c * ε) + d * ε)) := by
        refine mul_le_mul (by linarith) h1 (by positivity) (by linarith [sq_nonneg η])
    _ = _ := by ring

/-- **Drifting Parts Cannot All Be Followed**: suppose the values of `k` parts may drift by up to
`v` per round. If `k * v ≥ 8 * ε ^ 3`, then no method keeps the expected squared error of every part
below `ε ^ 2`, however it chooses its questions and however long it has been asking. There are a
speed `w ≤ v` and a number `W` of rounds with the following property. After any number `s` of quiet
rounds, one of the parts can drift for `W` rounds at speed `w`, up or down, while the others stay
put, so that at the end its expected squared error is at least `ε ^ 2`.

In other words some root mean square error is at least `(k * v) ^ (1 / 3) / 2`, while this is at
most `1 / 12`. By `rotation_follows`, asking the parts in turn brings all of them down to
`0.88 * (k * v) ^ (1 / 3)`, for `gain = 1`. -/
theorem drifting_parts_limit [Nonempty ι] {v ε : ℚ} (hε : 0 < ε ∧ ε ≤ 1 / 12)
    (hfast : 8 * ε ^ 3 ≤ Fintype.card ι * v) :
    ∃ (w : ℚ) (W : ℕ), (0 < w ∧ w ≤ v) ∧
      ∀ (s : ℕ) (q : (t : ℕ) → (Fin t → Bool) → ι) (f : (Fin (s + W) → Bool) → ι → ℚ),
        ∃ j, ε ^ 2 ≤ ∑ h, law (raised q (drift s w) j) (s + W) h *
            (f h j - (1 / 2 + w * W)) ^ 2 ∨
          ε ^ 2 ≤ ∑ h, law (raised q (fun t => -drift s w t) j) (s + W) h *
            (f h j - (1 / 2 - w * W)) ^ 2 := by
  obtain ⟨hε0, hε1⟩ := hε
  set k : ℚ := (Fintype.card ι : ℚ) with hk
  have hk1 : 1 ≤ k := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    rw [hk]
    exact_mod_cast this
  have hk0 : 0 < k := by linarith
  set w := 8 * ε ^ 3 / k with hw
  have hw0 : 0 < w := by positivity
  have hkw : k * w = 8 * ε ^ 3 := mul_div_cancel₀ _ hk0.ne'
  have hε2 : ε ^ 2 ≤ 1 / 144 := by nlinarith
  have hwε : w ≤ 1 / 18 * ε := by
    calc w ≤ 8 * ε ^ 3 := div_le_self (by positivity) hk1
      _ = 8 * ε ^ 2 * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hε0.le
  obtain ⟨W, hlow, hhigh⟩ := exists_rounds hw0 (by positivity : 0 ≤ 4 / 3 * ε)
  refine ⟨w, W, ⟨hw0, (div_le_iff₀ hk0).mpr (by linarith)⟩, fun s q f => ?_⟩
  set η := w * W with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 25 / 18 * ε := by linarith
  have hη2 : 4 * η ^ 2 ≤ 625 / 11664 := by
    have := pow_le_pow_left₀ hη0 hη1 2
    nlinarith
  obtain ⟨hdr, htold⟩ := drift_told hw0.le s W
  obtain ⟨j, hj, -⟩ := no_questioning_learns_all_parts q (σ := drift s w) (T := s + W) (m := 1 / 4)
    (fun t ht => (hdr t ht).trans (by nlinarith)) (by norm_num) (by
      refine le_of_mul_le_mul_right ?_ hw0
      rw [Finset.sum_mul, ← hk]
      refine htold.trans ((past_le hη0 hw0.le hη1 hwε hη2).trans ?_)
      have h1 : k * (1 / 4) * w = 2 * ε ^ 3 := by linarith
      rw [h1]
      refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) η f
  have hge : ε ^ 2 ≤ (1 - 1 / 4) ^ 2 * η ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hlow 2
    nlinarith
  exact ⟨j, hj.imp hge.trans hge.trans⟩

/-- **Drifting Parts Are Missed**: the same in terms of failure probabilities. If `k * v ≥
5 * ε ^ 3`, then one of the parts can drift at some speed `w ≤ v` so that at the end its estimate is
off by at least `ε` with probability at least `1 / 6`. -/
theorem drifting_parts_missed [Nonempty ι] {v ε : ℚ} (hε : 0 < ε ∧ ε ≤ 1 / 12)
    (hfast : 5 * ε ^ 3 ≤ Fintype.card ι * v) :
    ∃ (w : ℚ) (W : ℕ), (0 < w ∧ w ≤ v) ∧
      ∀ (s : ℕ) (q : (t : ℕ) → (Fin t → Bool) → ι) (f : (Fin (s + W) → Bool) → ι → ℚ),
        ∃ j, 1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => ε ≤ |f h j - (1 / 2 + w * W)|),
            law (raised q (drift s w) j) (s + W) h ∨
          1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => ε ≤ |f h j - (1 / 2 - w * W)|),
            law (raised q (fun t => -drift s w t) j) (s + W) h := by
  obtain ⟨hε0, hε1⟩ := hε
  set k : ℚ := (Fintype.card ι : ℚ) with hk
  have hk1 : 1 ≤ k := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    rw [hk]
    exact_mod_cast this
  have hk0 : 0 < k := by linarith
  set w := 5 * ε ^ 3 / k with hw
  have hw0 : 0 < w := by positivity
  have hkw : k * w = 5 * ε ^ 3 := mul_div_cancel₀ _ hk0.ne'
  have hε2 : ε ^ 2 ≤ 1 / 144 := by nlinarith
  have hwε : w ≤ 5 / 144 * ε := by
    calc w ≤ 5 * ε ^ 3 := div_le_self (by positivity) hk1
      _ = 5 * ε ^ 2 * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hε0.le
  obtain ⟨W, hlow, hhigh⟩ := exists_rounds hw0 hε0.le
  refine ⟨w, W, ⟨hw0, (div_le_iff₀ hk0).mpr (by linarith)⟩, fun s q f => ?_⟩
  set η := w * W with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 149 / 144 * ε := by linarith
  have hη2 : 4 * η ^ 2 ≤ 1 / 30 := by
    have := pow_le_pow_left₀ hη0 hη1 2
    nlinarith
  obtain ⟨hdr, htold⟩ := drift_told hw0.le s W
  have hhalf : ∀ t < s + W, |drift s w t| ≤ 1 / 2 := fun t ht => (hdr t ht).trans (by nlinarith)
  obtain ⟨j, -, hj⟩ := no_questioning_learns_all_parts q hhalf (m := 9 / 50) (by norm_num) (by
      refine le_of_mul_le_mul_right ?_ hw0
      rw [Finset.sum_mul, ← hk]
      refine htold.trans ((past_le hη0 hw0.le hη1 hwε hη2).trans ?_)
      have h1 : k * (9 / 50) * w = 9 / 10 * ε ^ 3 := by linarith
      rw [h1]
      refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) η f
  refine ⟨j, hj.imp (fun h => (le_trans (by norm_num) h).trans ?_)
    fun h => (le_trans (by norm_num) h).trans ?_⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlow.trans (Finset.mem_filter.mp hh).2⟩) fun h _ _ =>
        law_raised_nonneg q j hhalf h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlow.trans (Finset.mem_filter.mp hh).2⟩) fun h _ _ =>
        law_raised_nonneg q j (fun t ht => by rw [abs_neg]; exact hhalf t ht) h

end Limit

/-! ## §2. Asking the parts in turn keeps up below that limit -/

section Rotation

/-- Ask `k` questions in turn. -/
def turns (k : ℕ) [NeZero k] (t : ℕ) : Fin k := Fin.ofNat k t

theorem wait_turns_le (k : ℕ) [NeZero k] (i : Fin k) (t : ℕ) : wait (turns k) i t ≤ k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  -- The wait is at most one more than the time since the last turn of `i`.
  have key : ∀ t : ℕ, wait (turns k) i t ≤ (t + (k - 1 - i.1)) % k + 1 := fun t => by
    induction t with
    | zero => simp [wait]
    | succ t ih =>
      simp only [wait]
      split_ifs with hq
      · omega
      · have hne : t % k ≠ i.1 := fun h => hq (Fin.ext h)
        have hsucc : (t + 1 + (k - 1 - i.1)) % k = (t + (k - 1 - i.1)) % k + 1 := by
          have hi := i.2
          have hlt : (t + (k - 1 - i.1)) % k + 1 < k := by
            by_contra hge
            have h1 := Nat.mod_lt (t + (k - 1 - i.1)) hk
            have h2 : (t + (k - 1 - i.1)) % k = k - 1 := by omega
            have h3 : (t + (k - 1 - i.1) + (i.1 + 1)) % k = (k - 1 + (i.1 + 1)) % k := by
              rw [Nat.add_mod, h2, Nat.add_mod_mod]
            rw [show t + (k - 1 - i.1) + (i.1 + 1) = t + k by omega,
              show k - 1 + (i.1 + 1) = i.1 + k by omega, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt hi] at h3
            exact hne h3
          rw [show t + 1 + (k - 1 - i.1) = t + (k - 1 - i.1) + 1 by omega, Nat.add_mod,
            Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hlt]
        omega
  exact (key t).trans (Nat.mod_lt _ hk)

/-- **Drifting Parts Can Be Followed Below the Limit**: ask `k` parts in turn, and forecast each by
a tracker with step `4 * g * ε ^ 2 / (g ^ 2 + 4 * ε ^ 2)`, where `g` is its gain. If every value
moves at most `v` per round and `k * v ≤ 3 * ε ^ 3 / (2 * g ^ 2)`, then at every moment every part
has root mean square error at most `ε + r ^ n / 2`. Here `n` is how often it was asked so far and
`r = g ^ 2 / (g ^ 2 + 4 * ε ^ 2) < 1`, so the second term dies out.

`drifting_parts_limit` shows that no way of asking and estimating manages with `8 * ε ^ 3` in place
of `3 / 2 * ε ^ 3`. -/
theorem rotation_follows {k : ℕ} [NeZero k] {gain α : Fin k → ℚ}
    {lo hi : Fin k → (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} {ε v : ℚ}
    (hε : 0 < ε ∧ ε ≤ 1 / 3) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow (fun t _ => turns k t) (fun t => lo (turns k t) t)
      (fun t => hi (turns k t) t) α Y)
    (hunit : ∀ i t h₀, lo i t h₀ ≤ 1 ∧ 0 ≤ hi i t h₀) (hv : 0 ≤ v) (hlo : Slow lo v)
    (hhi : Slow hi v) (hslow : ∀ i, k * v ≤ 3 * ε ^ 3 / (2 * gain i ^ 2)) (T : ℕ) (i : Fin k) :
    let q : (t : ℕ) → (Fin t → Bool) → Fin k := fun t _ => turns k t
    let step : Fin k → ℚ := fun i => 4 * gain i * ε ^ 2 / (gain i ^ 2 + 4 * ε ^ 2)
    ∑ h, law (fun t h₀ => Y t h₀ (follow q step t h₀)) T h *
        distToInterval (lo i T h) (hi i T h) (tracked q step T h i) ^ 2 ≤
      (ε + (gain i ^ 2 / (gain i ^ 2 + 4 * ε ^ 2)) ^ (T.count fun t => turns k t = i) / 2) ^ 2 := by
  intro q step
  obtain ⟨hε0, hε1⟩ := hε
  have hε2 : ε ^ 2 ≤ 1 / 9 := by nlinarith
  have hstep : ∀ i, 0 < step i ∧ step i ≤ 1 / 2 := fun i => by
    have hgi := hg i
    refine ⟨by positivity, ?_⟩
    simp only [step]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_nonneg ε, mul_le_mul_of_nonneg_left hε2 (by linarith : 0 ≤ gain i)]
  have hgi := hg i
  have hg0 : 0 < gain i := by linarith
  set g := gain i with hgdef
  set r := g ^ 2 / (g ^ 2 + 4 * ε ^ 2) with hr
  have hβ : 1 - step i / g = r := by
    simp only [step, ← hgdef, hr]
    field_simp
    ring
  set y := ε - k * v with hy
  have hkv := hslow i
  rw [← hgdef] at hkv
  -- With `x = ε ^ 2 / g ^ 2` everything is a statement about one number.
  set x := ε ^ 2 / g ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 9 := by
    rw [hx, div_le_iff₀ (by positivity)]
    nlinarith
  have hylow : ε * (1 - 3 / 2 * x) ≤ y := by
    have : 3 * ε ^ 3 / (2 * g ^ 2) = ε * (3 / 2 * x) := by
      rw [hx]
      field_simp
    linarith
  have hylow0 : 0 ≤ ε * (1 - 3 / 2 * x) := mul_nonneg hε0.le (by linarith)
  have hask : ((1 - step i / gain i) * ε) ^ 2 + step i ^ 2 / 4 ≤ y ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ hylow0 hylow 2)
    have h1 : ((1 - step i / gain i) * ε) ^ 2 + step i ^ 2 / 4 = ε ^ 2 / (1 + 4 * x) := by
      rw [← hgdef, hβ, hr, hx]
      simp only [step, ← hgdef]
      field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ (1 - 3 / 2 * x) ^ 2 * (1 + 4 * x) := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1), mul_nonneg hx0 hx0]
    calc ε ^ 2 = ε ^ 2 * 1 := (mul_one _).symm
      _ ≤ ε ^ 2 * ((1 - 3 / 2 * x) ^ 2 * (1 + 4 * x)) := by gcongr
      _ = _ := by ring
  have hwait : ∀ t, y + v * wait (turns k) i t ≤ ε := fun t => by
    have h1 : (wait (turns k) i t : ℚ) ≤ k := by exact_mod_cast wait_turns_le k i t
    have := mul_le_mul_of_nonneg_left h1 hv
    linarith
  have hmain := error_at_any_moment (s := turns k) (i := i) hstep hg hα hY hanch hunit hv hlo hhi
    (hylow0.trans hylow) hask (fun t _ => hwait t) T
  rw [← hgdef, hβ] at hmain
  refine hmain.trans (pow_le_pow_left₀ ?_ (add_le_add_left (hwait T) _) 2)
  have h1 : 0 ≤ y := hylow0.trans hylow
  positivity

end Rotation

end Rati.Values.QuestionBudget
