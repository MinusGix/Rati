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
  part a small change goes unnoticed.
* **`learning_parts_needs`**: learning every part to within `ε / 2` takes more than
  `k / (120 * ε ^ 2)` questions, `k` times the order needed for one value.
* **`drifting_parts_limit`**: if parts may drift by `v` per round and `k * v ≥ 7680 * ε ^ 3`, no
  method keeps every part within `ε`, however long it has been asking.
* **`rotation_follows`**: asking the parts in turn does keep up if `k * v ≤ ε ^ 3 / (8 * gain ^ 2)`.

So for values that stay put a finer split takes longer, while for values that drift there is a
limit to how fine a split can be followed at all. The constants are far from tight.
-/

namespace Rati.Values.QuestionBudget

open scoped BigOperators
open Rati.LogicalInduction.BanditDefensiveLI Rati.LogicalInduction.ContextualBanditLI
open Rati.LogicalInduction.OnlineCalibration
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues

/-! ## §1. What a budget of questions cannot do -/

section Limit

variable {ι : Type*} [DecidableEq ι]

/-- Chances of a yes when only part `j` differs from `1 / 2`: it is `σ t` higher when asked at round
`t`. -/
def raised (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (j : ι) (t : ℕ) (h₀ : Fin t → Bool) : ℚ :=
  1 / 2 + if q t h₀ = j then σ t else 0

/-- The question asked, at rounds where a raise is possible. -/
private def hot (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (t : ℕ) (h₀ : Fin t → Bool) :
    Finset ι := if σ t = 0 then ∅ else {q t h₀}

/-- `raised`, but only for the first `N` askings of part `j` that a raise would affect. -/
private def capped (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (j : ι) (N t : ℕ)
    (h₀ : Fin t → Bool) : ℚ :=
  1 / 2 + if q t h₀ = j ∧ asked (hot q σ) j t h₀ < N then σ t else 0

private theorem capped_eq_raised (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (j : ι) (N : ℕ)
    {T : ℕ} (h : Fin T → Bool) (hN : asked (hot q σ) j T h ≤ N) :
    law (capped q σ j N) T h = law (raised q σ j) T h := by
  induction T with
  | zero => rfl
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [asked_snoc] at hN
    rw [law_snoc, law_snoc, ih h₀ (by omega)]
    have hsame : capped q σ j N T h₀ = raised q σ j T h₀ := by
      unfold capped raised
      by_cases h0 : σ T = 0
      · simp [h0]
      by_cases hq : q T h₀ = j
      · have hmem : j ∈ hot q σ T h₀ := by simp [hot, h0, hq]
        rw [ite_eq_left hmem] at hN
        have hlt : asked (hot q σ) j T h₀ < N := by omega
        simp [hq, hlt]
      · simp [hq]
    rw [hsame]

/-- With at most `N` raised chances the answers stay close to fair coin flips. -/
private theorem capped_sq_le (q : (t : ℕ) → (Fin t → Bool) → ι) {σ : ℕ → ℚ} {ε : ℚ} (j : ι) (N : ℕ)
    {T : ℕ} (hσ : ∀ t < T, 0 ≤ σ t ∧ σ t ≤ ε) :
    ∑ h, 2 ^ T * law (capped q σ j N) T h ^ 2 *
      (1 + 4 * ε ^ 2) ^ (N - min (asked (hot q σ) j T h) N) ≤ (1 + 4 * ε ^ 2) ^ N := by
  have hc : 1 ≤ 1 + 4 * ε ^ 2 := by nlinarith [sq_nonneg ε]
  induction T with
  | zero => simp [law, asked]
  | succ T ih =>
    refine le_trans ?_ (ih fun t ht => hσ t (Nat.lt_succ_of_lt ht))
    rw [sum_fin_succ_eq_sum_snoc]
    refine Finset.sum_le_sum fun h₀ _ => ?_
    simp only [Fintype.sum_bool, law_snoc, asked_snoc, ↓reduceIte, Bool.false_eq_true]
    set L := law (capped q σ j N) T h₀
    set n := asked (hot q σ) j T h₀ with hn
    set c := 1 + 4 * ε ^ 2 with hcdef
    have hL : 0 ≤ 2 ^ T * L ^ 2 := by positivity
    by_cases hsig : (q T h₀ = j ∧ n < N) ∧ σ T ≠ 0
    · obtain ⟨hsig, h0⟩ := hsig
      have hmem : j ∈ hot q σ T h₀ := by simp [hot, h0, hsig.1]
      have hr : capped q σ j N T h₀ = 1 / 2 + σ T := by
        rw [capped, ite_eq_left (show q T h₀ = j ∧ asked (hot q σ) j T h₀ < N from hsig)]
      rw [hr, ite_eq_left hmem]
      have hexp : N - min n N = N - min (n + 1) N + 1 := by have := hsig.2; omega
      rw [hexp, pow_succ]
      have hs := hσ T (Nat.lt_succ_self T)
      have hs2 : 1 + 4 * σ T ^ 2 ≤ c := by
        have := pow_le_pow_left₀ hs.1 hs.2 2
        rw [hcdef]
        linarith
      have hpow : 0 ≤ c ^ (N - min (n + 1) N) := by positivity
      calc _ = 2 ^ T * L ^ 2 * c ^ (N - min (n + 1) N) * (1 + 4 * σ T ^ 2) := by ring
        _ ≤ 2 ^ T * L ^ 2 * c ^ (N - min (n + 1) N) * c :=
            mul_le_mul_of_nonneg_left hs2 (mul_nonneg hL hpow)
        _ = _ := by ring
    · have hr : capped q σ j N T h₀ = 1 / 2 := by
        rw [capped]
        by_cases h0 : σ T = 0
        · simp [h0]
        · rw [ite_eq_right (show ¬ (q T h₀ = j ∧ asked (hot q σ) j T h₀ < N) from
            fun h => hsig ⟨h, h0⟩), add_zero]
      rw [hr]
      have hmono : c ^ (N - min (n + if j ∈ hot q σ T h₀ then 1 else 0) N) ≤ c ^ (N - min n N) :=
        pow_le_pow_right₀ hc (by split_ifs <;> omega)
      calc _ = 2 ^ T * L ^ 2 * c ^ (N - min (n + if j ∈ hot q σ T h₀ then 1 else 0) N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmono hL

private theorem half_law (T : ℕ) (h : Fin T → Bool) : law (fun _ _ => 1 / 2) T h = (1 / 2) ^ T := by
  induction T with
  | zero => simp [law]
  | succ T ih =>
    simp only [law, ih, pow_succ]
    split_ifs <;> norm_num

private theorem pow_le_of_small {x : ℚ} (hx : 0 ≤ x) (N : ℕ) (h : 10 * N * x ≤ 1) :
    (1 + x) ^ N ≤ 10 / 9 := by
  have key : ∀ M ≤ N, (1 + x) ^ M * (1 - M * x) ≤ 1 := fun M hM => by
    induction M with
    | zero => simp
    | succ M ih =>
      have h0 : 0 ≤ (1 + x) ^ M := by positivity
      have h1 : (1 + x) * (1 - (M + 1 : ℕ) * x) ≤ 1 - M * x := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) M) (sq_nonneg x), sq_nonneg x]
      calc _ = (1 + x) ^ M * ((1 + x) * (1 - (M + 1 : ℕ) * x)) := by ring
        _ ≤ (1 + x) ^ M * (1 - M * x) := mul_le_mul_of_nonneg_left h1 h0
        _ ≤ 1 := ih (by omega)
  have h1 := key N le_rfl
  have h2 : 0 ≤ (1 + x) ^ N := by positivity
  nlinarith

private theorem sum_union_le {T : ℕ} {P : (Fin T → Bool) → ℚ} (hP : ∀ h, 0 ≤ P h)
    (s t : Finset (Fin T → Bool)) : ∑ h ∈ s ∪ t, P h ≤ ∑ h ∈ s, P h + ∑ h ∈ t, P h := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun h _ => hP h)

variable [Fintype ι]

/-- Rounds at which a raise is possible. -/
def window (σ : ℕ → ℚ) (T : ℕ) : ℕ := ((Finset.range T).filter fun t => σ t ≠ 0).card

private theorem sum_asked (q : (t : ℕ) → (Fin t → Bool) → ι) (σ : ℕ → ℚ) (T : ℕ)
    (h : Fin T → Bool) : ∑ j, asked (hot q σ) j T h = window σ T := by
  induction T with
  | zero => simp [asked, window]
  | succ T ih =>
    have hw : window σ (T + 1) = window σ T + if σ T = 0 then 0 else 1 := by
      rw [window, Finset.range_add_one, Finset.filter_insert]
      by_cases h0 : σ T = 0
      · simp [h0, window]
      · simp [h0, window]
    rw [hw, ← ih (Fin.init h)]
    simp only [asked, Finset.sum_add_distrib]
    congr 1
    by_cases h0 : σ T = 0 <;> simp [hot, h0]

/-- **A Budget of Questions Must Be Shared**: `T` yes/no questions are asked about the parts of a
concept, each chosen freely from the answers so far. Compare the case where every answer is a fair
coin flip with the cases where the answers about one part `j` are raised by `σ t ≤ ε`. Only the
`window σ T` rounds with `σ t ≠ 0` can tell them apart. If `120 * window σ T * ε ^ 2` is at most the
number of parts, then whatever the questions and the estimates `f`, there is a part `j` that is not
estimated reliably. Either `f j` is off by at least `Δ / 2` from `x`
in the first case or from `x + Δ` in the second, with probability at least `1 / 6`. -/
theorem no_questioning_learns_all_parts [Nonempty ι] (q : (t : ℕ) → (Fin t → Bool) → ι) {T : ℕ}
    {σ : ℕ → ℚ} {ε : ℚ} (hε : ε ≤ 1 / 2) (hσ : ∀ t < T, 0 ≤ σ t ∧ σ t ≤ ε)
    (hT : 120 * window σ T * ε ^ 2 ≤ Fintype.card ι) {x Δ : ℚ} (f : (Fin T → Bool) → ι → ℚ) :
    ∃ j, 1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => Δ / 2 ≤ |f h j - x|),
        law (fun _ _ => 1 / 2) T h ∨
      1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => Δ / 2 ≤ |f h j - (x + Δ)|),
        law (raised q σ j) T h := by
  set P : (Fin T → Bool) → ℚ := law (fun _ _ => 1 / 2) T with hP
  have hP0 : ∀ h, 0 ≤ P h := law_nonneg (fun _ _ => by norm_num) T
  have hP1 : ∑ h, P h = 1 := law_sum_one _ T
  have hK : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- Some part is asked rarely on average when all answers are coin flips.
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset ι),
      ∑ h, P h * asked (hot q σ) j T h ≤ window σ T / Fintype.card ι := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hK.ne']
    refine le_of_eq ?_
    calc _ = ∑ h, P h * window σ T := Finset.sum_congr rfl fun h _ => by
          rw [← Finset.mul_sum]
          congr 1
          exact_mod_cast sum_asked q σ T h
      _ = window σ T := by rw [← Finset.sum_mul, hP1, one_mul]
  refine ⟨j, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set y : ℚ := 3 * window σ T / Fintype.card ι with hy
  have hy0 : 0 ≤ y := by positivity
  set N : ℕ := ⌊y⌋₊ with hN
  have hNy : (N : ℚ) ≤ y := Nat.floor_le hy0
  have hyN : y < N + 1 := Nat.lt_floor_add_one y
  set R : (Fin T → Bool) → ℚ := law (raised q σ j) T with hR
  set Q : (Fin T → Bool) → ℚ := law (capped q σ j N) T with hQ
  have hR0 : ∀ h, 0 ≤ R h := by
    have : ∀ m ≤ T, ∀ h : Fin m → Bool, 0 ≤ law (raised q σ j) m h := fun m hm => by
      induction m with
      | zero => exact fun _ => zero_le_one
      | succ m ih =>
        intro h
        have hs := hσ m hm
        refine mul_nonneg (ih (Nat.le_of_succ_le hm) _) ?_
        unfold raised
        split_ifs <;> linarith [hs.1, hs.2]
    exact this T le_rfl
  -- Askings beyond `N` are unlikely, and up to `N` the cap changes nothing.
  set A : Finset (Fin T → Bool) := Finset.univ.filter fun h => Δ / 2 ≤ |f h j - x| with hA
  set G : Finset (Fin T → Bool) := Finset.univ.filter fun h => asked (hot q σ) j T h ≤ N with hG
  have hmany : ∑ h ∈ Finset.univ.filter (fun h => ¬ asked (hot q σ) j T h ≤ N), P h < 1 / 3 := by
    have hsub : Finset.univ.filter (fun h => ¬ asked (hot q σ) j T h ≤ N) ⊆
        Finset.univ.filter fun h => (N : ℚ) + 1 ≤ asked (hot q σ) j T h := fun h hh => by
      have := not_le.mp (Finset.mem_filter.mp hh).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast this⟩
    have hN1 : (0 : ℚ) < N + 1 := by positivity
    calc _ ≤ ∑ h ∈ Finset.univ.filter (fun h => (N : ℚ) + 1 ≤ asked (hot q σ) j T h), P h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => hP0 h
      _ ≤ (∑ h, P h * asked (hot q σ) j T h) / (N + 1) :=
          rat_markov_ineq hP0 (fun h => Nat.cast_nonneg _) hN1
      _ ≤ window σ T / Fintype.card ι / (N + 1) := div_le_div_of_nonneg_right hj hN1.le
      _ < 1 / 3 := by
          rw [div_lt_iff₀ hN1]
          have : y = 3 * (window σ T / Fintype.card ι) := by rw [hy]; ring
          linarith
  have hsame : ∀ h ∈ Aᶜ ∩ G, Q h = R h := fun h hh =>
    capped_eq_raised q σ j N h (Finset.mem_filter.mp (Finset.mem_inter.mp hh).2).2
  have hRsmall : ∑ h ∈ Aᶜ ∩ G, Q h < 1 / 6 := by
    rw [Finset.sum_congr rfl hsame]
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
      fun h _ _ => hR0 h) h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hnot : ¬ Δ / 2 ≤ |f h j - x| := fun hle =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hh).1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hlt := abs_lt.mp (not_le.mp hnot)
    rw [le_abs]
    right
    linarith [hlt.2]
  have hPbig : 1 / 2 < ∑ h ∈ Aᶜ ∩ G, P h := by
    have hcover : (Finset.univ : Finset (Fin T → Bool)) ⊆
        (Aᶜ ∩ G) ∪ (A ∪ Finset.univ.filter fun h => ¬ asked (hot q σ) j T h ≤ N) := fun h _ => by
      by_cases hAh : h ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hAh)
      by_cases hGh : asked (hot q σ) j T h ≤ N
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hAh,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGh⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGh⟩))
    have hle : 1 ≤ ∑ h ∈ Aᶜ ∩ G, P h + (∑ h ∈ A, P h +
        ∑ h ∈ Finset.univ.filter (fun h => ¬ asked (hot q σ) j T h ≤ N), P h) := by
      rw [← hP1]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun h _ _ => hP0 h).trans ?_
      linarith [sum_union_le hP0 (Aᶜ ∩ G) (A ∪ Finset.univ.filter fun h =>
        ¬ asked (hot q σ) j T h ≤ N), sum_union_le hP0 A
          (Finset.univ.filter fun h => ¬ asked (hot q σ) j T h ≤ N)]
    linarith
  have hgap : 1 / 3 < ∑ h ∈ Aᶜ ∩ G, (P h - Q h) := by
    rw [Finset.sum_sub_distrib]
    linarith
  -- But the capped answers are too close to coin flips for such a gap.
  set c : ℚ := 1 + 4 * ε ^ 2 with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [sq_nonneg ε]
  have hsq : ∑ h, 2 ^ T * Q h ^ 2 ≤ c ^ N := by
    refine le_trans (Finset.sum_le_sum fun h _ => ?_) (capped_sq_le q j N hσ)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc1)
  have hcN : c ^ N ≤ 10 / 9 := by
    refine pow_le_of_small (by positivity) N ?_
    have h3 : 40 * N * ε ^ 2 ≤ 40 * y * ε ^ 2 := by gcongr
    have h4 : 40 * y * ε ^ 2 ≤ 1 := by
      rw [hy, show 40 * (3 * (window σ T : ℚ) / Fintype.card ι) * ε ^ 2 =
        120 * window σ T * ε ^ 2 / Fintype.card ι by ring, div_le_one hK]
      exact hT
    linarith
  have htwo : (2 : ℚ) ^ T * (1 / 2) ^ T = 1 := by rw [← mul_pow]; norm_num
  have hdist : 2 ^ T * ∑ h, (P h - Q h) ^ 2 ≤ 1 / 9 := by
    have hQ1 : ∑ h, 2 * 1 * Q h = 2 := by
      rw [← Finset.mul_sum, show ∑ h, Q h = 1 from law_sum_one _ T]
      norm_num
    have hexp : 2 ^ T * ∑ h, (P h - Q h) ^ 2 = ∑ h, 2 ^ T * Q h ^ 2 - 1 := by
      calc _ = ∑ h, (2 ^ T * Q h ^ 2 - 2 * (2 ^ T * (1 / 2) ^ T) * Q h +
            (2 ^ T * (1 / 2) ^ T) * (1 / 2) ^ T) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [show P h = (1 / 2) ^ T from half_law T h]
            ring
        _ = ∑ h, 2 ^ T * Q h ^ 2 - 2 + 2 ^ T * (1 / 2) ^ T := by
            rw [htwo, Finset.sum_add_distrib, Finset.sum_sub_distrib, hQ1, Finset.sum_const,
              Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, one_mul]
            push_cast
            rw [htwo]
        _ = _ := by rw [htwo]; ring
    linarith
  have hcs : (∑ h ∈ Aᶜ ∩ G, (P h - Q h)) ^ 2 ≤ 1 / 9 := by
    have hcard : ((Aᶜ ∩ G).card : ℚ) ≤ 2 ^ T := by
      have := Finset.card_le_univ (Aᶜ ∩ G)
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this
    calc _ ≤ ((Aᶜ ∩ G).card : ℚ) * ∑ h ∈ Aᶜ ∩ G, (P h - Q h) ^ 2 := sq_sum_le_card_mul_sum_sq _ _
      _ ≤ 2 ^ T * ∑ h, (P h - Q h) ^ 2 := mul_le_mul hcard
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ 1 / 9 := hdist
  nlinarith

/-- **Learning `k` Parts Takes `k` Times as Many Questions**: to learn every part to within `ε / 2`,
each with failure probability below `1 / 6`, takes more than `k / (120 * ε ^ 2)` yes/no questions,
where `k` is the number of parts. Choosing the questions cleverly does not help. One value alone can
be learned from a number of questions of order `1 / ε ^ 2` (`repeated_question_error_le`). -/
theorem learning_parts_needs [Nonempty ι] (q : (t : ℕ) → (Fin t → Bool) → ι) {T : ℕ} {ε : ℚ}
    (hε : 0 < ε ∧ ε ≤ 1 / 2) (hT : T ≤ Fintype.card ι / (120 * ε ^ 2))
    (f : (Fin T → Bool) → ι → ℚ) :
    ∃ j, 1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => ε / 2 ≤ |f h j - 1 / 2|),
        law (fun _ _ => 1 / 2) T h ∨
      1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => ε / 2 ≤ |f h j - (1 / 2 + ε)|),
        law (raised q (fun _ => ε) j) T h := by
  have h0 := hε.1
  refine no_questioning_learns_all_parts q hε.2 (fun _ _ => ⟨hε.1.le, le_rfl⟩) ?_ f
  rw [show window (fun _ => ε) T = T by simp [window, h0.ne']]
  rw [le_div_iff₀ (by positivity)] at hT
  linarith

/-- **Drifting Parts Cannot All Be Followed**: suppose that near the end of a run one of `k` parts
may drift upwards by `v` per round while everything else stays put. If `k * v ≥ 7680 * ε ^ 3`, there
is a number `W` of rounds of drift after which no method, however it chose its questions, knows
every part's current value to within `ε`. For some part it is off by at least `ε` with probability
at least `1 / 6`, either when nothing has moved or when that part has drifted. This holds for every
number `s` of earlier rounds, so a longer run does not help.

So the error that cannot be avoided is of order `(k * v) ^ (1 / 3)`. For `k = 1` this says that the
speed `ε ^ 3 / (8 * gain ^ 2)` in `speed_limit` is of the best possible order. -/
theorem drifting_parts_limit [Nonempty ι] {v ε : ℚ} (hε : 0 < ε ∧ ε ≤ 1 / 8)
    (hv : 0 < v ∧ v ≤ 2 * ε) (hfast : 7680 * ε ^ 3 ≤ Fintype.card ι * v) :
    ∃ W : ℕ, ∀ (s : ℕ) (q : (t : ℕ) → (Fin t → Bool) → ι) (f : (Fin (s + W) → Bool) → ι → ℚ),
      ∃ j, 1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => ε ≤ |f h j - 1 / 2|),
          law (fun _ _ => 1 / 2) (s + W) h ∨
        1 / 6 ≤ ∑ h ∈ Finset.univ.filter (fun h => ε ≤ |f h j - (1 / 2 + v * W)|),
          law (raised q (fun t => if t < s then 0 else v * ((t : ℚ) - s + 1)) j) (s + W) h := by
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hv0, hv1⟩ := hv
  obtain ⟨W, hlow, hhigh⟩ : ∃ W : ℕ, 2 * ε ≤ v * W ∧ v * W ≤ 4 * ε := by
    refine ⟨⌈2 * ε / v⌉₊, ?_, ?_⟩
    · have := Nat.le_ceil (2 * ε / v)
      rw [div_le_iff₀ hv0] at this
      linarith
    · have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ε / v)
      have h1 := mul_le_mul_of_nonneg_left this.le hv0.le
      rw [mul_add, mul_div_cancel₀ _ hv0.ne', mul_one] at h1
      linarith
  refine ⟨W, fun s q f => ?_⟩
  have hW0 : (0 : ℚ) ≤ W := Nat.cast_nonneg _
  set σ : ℕ → ℚ := fun t => if t < s then 0 else v * ((t : ℚ) - s + 1) with hσdef
  have hσ : ∀ t < s + W, 0 ≤ σ t ∧ σ t ≤ v * W := fun t ht => by
    simp only [hσdef]
    split_ifs with hts
    · exact ⟨le_rfl, by positivity⟩
    · have h1 : (s : ℚ) ≤ t := by exact_mod_cast not_lt.mp hts
      have h2 : (t : ℚ) + 1 ≤ s + W := by exact_mod_cast ht
      exact ⟨mul_nonneg hv0.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hv0.le⟩
  have hwin : window σ (s + W) ≤ W := by
    have hsub : (Finset.range (s + W)).filter (fun t => σ t ≠ 0) ⊆ Finset.Ico s (s + W) :=
      fun t ht => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_Ico.mpr ⟨?_, Finset.mem_range.mp h1⟩
        by_contra hlt
        exact h2 (by simp [hσdef, not_le.mp hlt])
    calc window σ (s + W) ≤ (Finset.Ico s (s + W)).card := Finset.card_le_card hsub
      _ = W := by simp
  obtain ⟨j, hj⟩ := no_questioning_learns_all_parts q (T := s + W) (σ := σ) (ε := v * W)
    (by linarith) hσ (by
      have h0 : (window σ (s + W) : ℚ) ≤ W := by exact_mod_cast hwin
      have h1 : v * (120 * W * (v * W) ^ 2) ≤ v * Fintype.card ι := by
        calc v * (120 * W * (v * W) ^ 2) = 120 * (v * W) ^ 3 := by ring
          _ ≤ 120 * (4 * ε) ^ 3 := by gcongr
          _ = 7680 * ε ^ 3 := by ring
          _ ≤ v * Fintype.card ι := by linarith
      have h2 : 120 * (window σ (s + W) : ℚ) * (v * W) ^ 2 ≤ 120 * W * (v * W) ^ 2 := by gcongr
      exact h2.trans (le_of_mul_le_mul_left h1 hv0)) (x := 1 / 2) (Δ := v * W) f
  refine ⟨j, hj.imp (fun h => h.trans ?_) fun h => h.trans ?_⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
      law_nonneg (fun _ _ => by norm_num) _ h
    have h4 := (Finset.mem_filter.mp hh).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ => ?_
    · have h4 := (Finset.mem_filter.mp hh).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    · have : ∀ m ≤ s + W, ∀ h : Fin m → Bool, 0 ≤ law (raised q σ j) m h := fun m hm => by
        induction m with
        | zero => exact fun _ => zero_le_one
        | succ m ih =>
          intro h
          have hs := hσ m hm
          refine mul_nonneg (ih (Nat.le_of_succ_le hm) _) ?_
          unfold raised
          split_ifs <;> linarith [hs.1, hs.2]
      exact this _ le_rfl h

end Limit

/-! ## §2. Asking the parts in turn keeps up below that limit -/

section Rotation

variable {ι : Type*} [DecidableEq ι]

/-- Rounds since question `i` was last asked, or since the start. -/
def age (q : (t : ℕ) → (Fin t → Bool) → ι) (i : ι) : (t : ℕ) → (Fin t → Bool) → ℕ
  | 0, _ => 0
  | t + 1, h => if i = q t (Fin.init h) then 1 else age q i t (Fin.init h) + 1

/-- Values of all questions, each moving at most `v` per round. They may depend on the answers. -/
def Slow (val : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (v : ℚ) : Prop :=
  ∀ i t h₀ b, |val i (t + 1) (Fin.snoc h₀ b) - val i t h₀| ≤ v

theorem lastSeen_near {q : (t : ℕ) → (Fin t → Bool) → ι} {val : ι → (t : ℕ) → (Fin t → Bool) → ℚ}
    {v : ℚ} (hval : Slow val v) (i : ι) (T : ℕ) (h : Fin T → Bool)
    (hask : asked (one q) i T h ≠ 0) :
    |val i T h - lastSeen q (fun t h₀ => val (q t h₀) t h₀) T h i| ≤ v * age q i T h := by
  induction T with
  | zero => exact absurd rfl hask
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    have hmove := hval i T h₀ b
    rw [lastSeen_snoc]
    simp only [age, Fin.init_snoc]
    by_cases hq : i = q T h₀
    · rw [ite_eq_left hq, ite_eq_left hq, ← hq]
      simpa using hmove
    · rw [ite_eq_right hq, ite_eq_right hq]
      have hne : i ∉ one q T h₀ := fun h => hq (Finset.mem_singleton.mp h)
      rw [asked_snoc, ite_eq_right hne, add_zero] at hask
      have := (abs_sub_le (val i (T + 1) (Fin.snoc h₀ b)) (val i T h₀)
        (lastSeen q (fun t h₀ => val (q t h₀) t h₀) T h₀ i)).trans (add_le_add hmove (ih h₀ hask))
      push_cast
      linarith

/-- Between two askings at most `m` rounds apart a value moves at most `m * v`. -/
theorem shift_le_of_slow {q : (t : ℕ) → (Fin t → Bool) → ι}
    {lo hi : ι → (t : ℕ) → (Fin t → Bool) → ℚ} {v : ℚ} (hv : 0 ≤ v) (hlo : Slow lo v)
    (hhi : Slow hi v) {m : ℕ} {t : ℕ} {h₀ : Fin t → Bool} (hage : age q (q t h₀) t h₀ ≤ m) :
    shift q (fun t h₀ => lo (q t h₀) t h₀) (fun t h₀ => hi (q t h₀) t h₀) t h₀ ≤ m * v := by
  have hm : v * age q (q t h₀) t h₀ ≤ m * v := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hage) hv
  rw [shift]
  split_ifs with h0
  · positivity
  · exact max_le ((lastSeen_near hlo _ t h₀ h0).trans hm) ((lastSeen_near hhi _ t h₀ h0).trans hm)

/-- Ask `k` questions in turn. -/
def rotation (k : ℕ) [NeZero k] (t : ℕ) (_ : Fin t → Bool) : Fin k := Fin.ofNat k t

theorem age_rotation_le (k : ℕ) [NeZero k] (t : ℕ) (h₀ : Fin t → Bool) :
    age (rotation k) (rotation k t h₀) t h₀ ≤ k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  -- The age of `i` is at most one more than the time since its last turn.
  have key : ∀ (i : Fin k) (t : ℕ) (h : Fin t → Bool),
      age (rotation k) i t h ≤ (t + (k - 1 - i.1)) % k + 1 := fun i t h => by
    induction t with
    | zero => simp [age]
    | succ t ih =>
      have hih := ih (Fin.init h)
      simp only [age]
      split_ifs with hq
      · omega
      · have hne : t % k ≠ i.1 := fun h => hq (Fin.ext h.symm)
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
  exact (key _ t h₀).trans (Nat.mod_lt _ hk)

/-- **Drifting Parts Can Be Followed Below the Limit**: ask `k` parts in turn. If each part's value
moves at most `v` per round and `k * v ≤ ε ^ 3 / (8 * gain i ^ 2)`, then every part is followed to
within a root mean square error of about `ε`, in the sense of `speed_limit`. `drifting_parts_limit`
shows that no way of asking allows `k * v` to be larger than a constant times `ε ^ 3`. -/
theorem rotation_follows {k : ℕ} [NeZero k] {gain α : Fin k → ℚ}
    {lo hi : Fin k → (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} {ε v : ℚ}
    (hε : 0 < ε ∧ ε ≤ 1) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow (rotation k) (fun t h₀ => lo (rotation k t h₀) t h₀)
      (fun t h₀ => hi (rotation k t h₀) t h₀) α Y)
    (hunit : ∀ i t h₀, lo i t h₀ ≤ 1 ∧ 0 ≤ hi i t h₀) (hv : 0 ≤ v) (hlo : Slow lo v)
    (hhi : Slow hi v) (hslow : ∀ i, k * v ≤ ε ^ 3 / (8 * gain i ^ 2)) (ℓ : Fin k → ℕ) (T : ℕ) :
    let lo' := fun t h₀ => lo (rotation k t h₀) t h₀
    let hi' := fun t h₀ => hi (rotation k t h₀) t h₀
    let step : Fin k → ℚ := fun i => ε ^ 2 / (2 * gain i)
    let F := follow (rotation k) step
    let good := kept (rotation k) step gain lo' hi' ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i,
      ∑ t ∈ rounds (one (rotation k)) i T h,
          distToInterval (lo' t (before h t)) (hi' t (before h t)) (F t (before h t)) ^ 2 ≤
        ε ^ 2 * asked (one (rotation k)) i T h / 2 + gain i ^ 2 / ε ^ 2 + 4 * gain i ^ 2 * ℓ i :=
  speed_limit hε hg hα hY hanch (fun t h₀ => hunit _ t h₀)
    (fun t h₀ => (shift_le_of_slow hv hlo hhi (age_rotation_le k t h₀)).trans (hslow _)) ℓ T

end Rotation

end Rati.Values.QuestionBudget
