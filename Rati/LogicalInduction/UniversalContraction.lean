/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalContractionBlock

/-!
# Contraction forces safe price paths to agree at finite total cost

Suppose that after L nights every portfolio of unit spread has spread at
most ρ, with 0 ≤ ρ < 1. On any tail where both markets have centered prices
and variation budgets V and U, their total relative disagreement costs
at most L(V+U)/(1-ρ), up to arbitrary slack in choosing upper bounds.
Each date may use a different portfolio to test the disagreement.

All estimates involve finite sums over the original price field. No
boundedness of individual claims or common surviving world is needed.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {V U ρ C ε : R} {L m n t : ℕ}

/-- The terminal L entries give a crude bound. Taking an approximate
maximum of the now bounded totals removes that terminal allowance. -/
private theorem absorb [Archimedean R] {S : ℕ → R} (mono : Monotone S)
    (nn : 0 ≤ ρ) (lt : ρ < 1) (inc : ∀ i ≥ m, S (i + L) ≤ S i + L)
    (step : ∀ i ≥ m, S i ≤ C + ρ * S (i + L)) (n : ℕ) : (1 - ρ) * S n ≤ C := by
  have pos := sub_pos.mpr lt
  have cap : BddAbove (Set.range S) := by
    refine ⟨(C + ρ * L) / (1 - ρ), ?_⟩
    rintro _ ⟨i, rfl⟩
    refine (mono (le_max_left i m)).trans ((le_div_iff₀' pos).mpr ?_)
    have h := le_max_right i m
    linarith only [step _ h, mul_le_mul_of_nonneg_left (inc _ h) nn]
  by_contra! bad
  let d := (1 - ρ) * S n - C
  have hd : 0 < d := sub_pos.mpr bad
  obtain ⟨_, ⟨k, rfl⟩, best⟩ := near_max (Set.range_nonempty S) cap (half_pos hd)
  have high (i : ℕ) : S i ≤ S (max k m) + d / 2 :=
    (best _ (Set.mem_range_self i)).trans (add_le_add_left (mono (le_max_left ..)) _)
  have left := mul_le_mul_of_nonneg_left (high n) pos.le
  have right := mul_le_mul_of_nonneg_left (high (max k m + L)) nn
  unfold d at left right hd
  linarith only [left, right, hd, step _ (le_max_right k m)]

private theorem gap_step {p p' q q' : Φ → R} {r : Portfolio Φ R} {e d : R}
    (near : e ≤ |value p r - value q r| + ε)
    (later : |value p' r - value q' r| ≤ d * ρ) :
    e ≤ |value p' r - value p r| + |value q' r - value q r| + ρ * d + ε := by
  have first := abs_sub_le (value p r) (value p' r) (value q r)
  rw [abs_sub_comm (value p r) (value p' r)] at first
  linarith only [first, near, later, abs_sub_le (value p' r) (value q' r) (value q r)]

variable [Archimedean R]

/-- A budget for the whole error schedule. The initial coarse comparison
follows automatically from two centered quotes by `Centered.within_one`. -/
theorem contraction_budget (live : ∀ i, (W.atDay i).Nonempty)
    (nn : 0 ≤ ρ) (lt : ρ < 1)
    (shrink : ∀ i ≥ m, ∀ q, Spread (W.atDay i) eval q 1 → Spread (W.atDay (i + L)) eval q ρ)
    (pv : VariationAt W eval P m V) (qv : VariationAt W eval Q m U)
    (coarse : ∀ i ≥ m, Within (W.atDay i) eval (P i) (Q i) 1)
    (slack : 0 < ε) :
    ∃ e : ℕ → R, (∀ i, 0 ≤ e i) ∧ (∀ i ≥ m, Within (W.atDay i) eval (P i) (Q i) (e i)) ∧
      ∀ n, (1 - ρ) * (∑ i ∈ range n, e i) ≤ L * (V + U) + ε := by
  let η (i : ℕ) := ε * (1 / 2 : R) ^ (i + 1)
  have positive (i) : 0 < η i := by unfold η; positivity
  choose! e H lower upper unit near test using
    fun i hi => (coarse i hi).witness (positive i)
  let S (n) := ∑ i ∈ Ico m n, e i
  have mono : Monotone S := fun _ _ h => sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico le_rfl h) (fun i hi _ => lower i (mem_Ico.mp hi).1)
  have inc (n) (hn : m ≤ n) : S (n + L) ≤ S n + L := by
    unfold S
    rw [← sum_Ico_consecutive e hn (Nat.le_add_right ..)]
    refine add_le_add le_rfl ?_
    have bound := sum_le_sum (s := Ico n (n + L)) fun i hi => upper i (hn.trans (mem_Ico.mp hi).1)
    simpa using bound
  have step (n) (hn : m ≤ n) : S n ≤ L * (V + U) + ε + ρ * S (n + L) := by
    have good (i) (hi : i ∈ Ico m n) := unit i (mem_Ico.mp hi).1
    have total := sum_le_sum (s := Ico m n) fun i hi =>
      gap_step (test i (mem_Ico.mp hi).1)
        (near (i + L) (by have := (mem_Ico.mp hi).1; omega) _ ρ nn
          (shrink i (mem_Ico.mp hi).1 _ (good i hi)))
    simp only [sum_add_distrib, ← mul_sum, sum_Ico_add' e] at total
    have shift : (∑ i ∈ Ico (m + L) (n + L), e i) ≤ S (n + L) :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.le_add_right ..))
        (fun i hi _ => lower i (mem_Ico.mp hi).1)
    have error : ∑ i ∈ Ico m n, η i ≤ ε := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (n + 1))
        (fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans (Nat.lt_succ_self n)))
        (fun i _ _ => (positive i).le)) ?_
      unfold η
      rw [← mul_sum, Rati.Math.sum_half_pow_succ]
      exact mul_le_of_le_one_right slack.le (sub_le_self _ (by positivity))
    unfold S at shift ⊢
    linarith only [total, pv.block_sum live hn H good L, qv.block_sum live hn H good L,
      error, mul_le_mul_of_nonneg_left shift nn]
  refine ⟨fun i => if m ≤ i then e i else 0, ?_, fun i hi => by simpa [hi] using near i hi,
    fun n => ?_⟩
  · intro i
    change 0 ≤ if m ≤ i then e i else 0
    split
    · exact lower i ‹_›
    · exact le_rfl
  have cut : (range n).filter (m ≤ ·) = Ico m n := by ext; simp [and_comm]
  rw [← sum_filter, cut]
  exact absorb mono nn lt inc step n

/-- The estimate on any actual sequence of unit portfolios has no slack. -/
theorem VariationAt.disagreement (pv : VariationAt W eval P m V)
    (qv : VariationAt W eval Q m U) (live : ∀ i, (W.atDay i).Nonempty)
    (nn : 0 ≤ ρ) (lt : ρ < 1)
    (shrink : ∀ i ≥ m, ∀ q, Spread (W.atDay i) eval q 1 → Spread (W.atDay (i + L)) eval q ρ)
    (coarse : ∀ i ≥ m, Within (W.atDay i) eval (P i) (Q i) 1)
    (H : Trader Φ R) (unit : ∀ i ∈ Ico m n, Spread (W.atDay i) eval (H i) 1) :
    (1 - ρ) * (∑ i ∈ Ico m n, |value (P i) (H i) - value (Q i) (H i)|) ≤ L * (V + U) := by
  by_contra! bad
  obtain ⟨e, nonneg, within, bound⟩ :=
    contraction_budget live nn lt shrink pv qv coarse (half_pos (sub_pos.mpr bad))
  have test : (∑ i ∈ Ico m n, |value (P i) (H i) - value (Q i) (H i)|) ≤ ∑ i ∈ range n, e i := by
    refine le_trans (sum_le_sum (g := e) ?_) (sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (fun i _ _ => nonneg i))
    intro i hi
    simpa using within i (mem_Ico.mp hi).1 _ 1 zero_le_one (unit i hi)
  linarith only [bad, bound n, mul_le_mul_of_nonneg_left test (sub_pos.mpr lt).le]

/-- Uniform contraction over a fixed number of nights forces a finite
total price error on a tail, even for individually unbounded claims. -/
theorem close_of_block_contraction (live : ∀ i, (W.atDay i).Nonempty)
    (nn : 0 ≤ ρ) (lt : ρ < 1)
    (shrink : ∀ i ≥ t, ∀ q, Spread (W.atDay i) eval q 1 → Spread (W.atDay (i + L)) eval q ρ)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) :
    ∃ (m : ℕ) (e : ℕ → R), FiniteCost e ∧ ∀ i ≥ m, Within (W.atDay i) eval (P i) (Q i) (e i) := by
  obtain ⟨_, ⟨a, _, _, pc⟩, b, V, pv⟩ := unrestricted_iff.mp psafe
  obtain ⟨_, ⟨c, _, _, qc⟩, d, U, qv⟩ := unrestricted_iff.mp qsafe
  let m := max t (max (max a b) (max c d))
  have coarse (i) (hi : m ≤ i) : Within (W.atDay i) eval (P i) (Q i) 1 :=
    (pc i (by unfold m at hi; omega)).within_one (qc i (by unfold m at hi; omega)) (live i)
  obtain ⟨e, nonneg, close, cap⟩ := contraction_budget live nn lt
    (fun i hi => shrink i ((le_max_left ..).trans hi)) (pv.later (by unfold m; omega : b ≤ m))
    (qv.later (by unfold m; omega : d ≤ m)) coarse zero_lt_one
  exact ⟨m, e, ⟨nonneg, _, fun n => (le_div_iff₀' (sub_pos.mpr lt)).mpr (cap n)⟩, close⟩

/-- The overnight case. Existence of plausible worlds is required
separately at each date, with no assumption on the intersection. -/
theorem close_of_contraction (live : ∀ i, (W.atDay i).Nonempty)
    (pos : 0 < ρ) (lt : ρ < 1)
    (shrink : ∀ i ≥ t, ∀ q, Spread (W.atDay i) eval q 1 → Spread (W.atDay (i + 1)) eval q ρ)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) :
    ∃ (m : ℕ) (e : ℕ → R), FiniteCost e ∧ ∀ i ≥ m, Within (W.atDay i) eval (P i) (Q i) (e i) :=
  close_of_block_contraction live pos.le lt shrink psafe qsafe

end Rati.LogicalInduction.Universal
