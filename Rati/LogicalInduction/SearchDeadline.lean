/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveBounds

/-!
# Testing proof-search forecasts at two deadlines

One run has at most one first acceptance cost. The short and long deadlines
refer to the same saved run, including its setup and proof check. Failure to
finish is not a refutation of the mathematical statement. No relation between
two different launches or two different tactics is assumed.

A registered policy may pick a different run and deadlines in response to
past prices. Its selected monotonicity violations have bounded total squared
size on a protected market. This does not require eventual settlement.
-/

namespace Rati.LogicalInduction.SearchDeadline

open Adaptive AdaptiveTests MovingClaims

variable {I World : Type*}

/-- A run identifier must include the task, action, and any seed or repetition. -/
abbrev Claim (I : Type*) := I × ℕ

/-- No receipt means no acceptance in the recorded run. -/
def paid (cost : World → I → Option ℕ) (w : World) (q : Claim I) : ℚ :=
  match cost w q.1 with
  | some t => if t ≤ q.2 then 1 else 0
  | none => 0

/-!
## Three repetitions of an action

A median receipt arrives when any two of the three repetitions have a
receipt. Missing proofs behave like infinite cost. This is a statistic
of replicated runs. It is not the cost of executing all three in sequence.
-/

namespace Receipt

def arrives (t : Option ℕ) (h : ℕ) : Prop := ∃ v, t = some v ∧ v ≤ h

def both : Option ℕ → Option ℕ → Option ℕ
  | some i, some j => some (max i j)
  | _, _ => none

def either : Option ℕ → Option ℕ → Option ℕ
  | some i, some j => some (min i j)
  | none, t | t, none => t

def median (a b c : Option ℕ) : Option ℕ :=
  either (both a b) (either (both a c) (both b c))

theorem both_iff (a b : Option ℕ) (h : ℕ) :
    arrives (both a b) h ↔ arrives a h ∧ arrives b h := by
  cases a <;> cases b <;> simp [arrives, both, max_le_iff]

theorem either_iff (a b : Option ℕ) (h : ℕ) :
    arrives (either a b) h ↔ arrives a h ∨ arrives b h := by
  cases a <;> cases b <;> simp [arrives, either, min_le_iff]

theorem median_iff (a b c : Option ℕ) (h : ℕ) :
    arrives (median a b c) h ↔
      (arrives a h ∧ arrives b h) ∨ (arrives a h ∧ arrives c h) ∨
      (arrives b h ∧ arrives c h) := by
  simp only [median, either_iff, both_iff]

theorem paid_iff (cost : World → I → Option ℕ) (w : World) (r : I) (h : ℕ) :
    paid cost w (r, h) = 1 ↔ arrives (cost w r) h := by
  simp only [paid]
  cases cost w r with
  | none => simp [arrives]
  | some n =>
    by_cases he : n ≤ h <;> simp [arrives, he]

end Receipt

structure Comparison (I : Type*) where
  run : I
  short : ℕ
  extra : ℕ

namespace Comparison

def early (r : Comparison I) : Claim I := (r.run, r.short)
def late (r : Comparison I) : Claim I := (r.run, r.short + r.extra)

def test (r : Comparison I) : Test (Claim I) :=
  ⟨[(r.early, 1), (r.late, -1)], 0, 1, zero_le_one⟩

def reversal (r : Comparison I) (p : Claim I → ℚ) : ℚ := max 0 (p r.early - p r.late)

theorem quote (r : Comparison I) (p : Claim I → ℚ) :
    r.test.quote p = p r.early - p r.late := by
  simp [Test.quote, test, sub_eq_add_neg]

theorem valid (r : Comparison I) (cost : World → I → Option ℕ) (w : World) :
    r.test.quote (paid cost w) ≤ r.test.upper := by
  rw [quote]
  change _ ≤ (0 : ℚ)
  simp only [paid, early, late]
  cases cost w r.run with
  | none => simp
  | some t =>
    by_cases h : t ≤ r.short
    · simp [h, h.trans (Nat.le_add_right r.short r.extra)]
    · by_cases h' : t ≤ r.short + r.extra <;> simp [h, h']

theorem squared (r : Comparison I) (p : Claim I → ℚ) :
    r.test.loss p = r.reversal p ^ 2 := by
  rw [Test.loss, Test.excess, quote]
  change (1 : ℚ) * (max 0 (p r.early - p r.late - 0)) ^ 2 = _
  simp [reversal]

end Comparison

abbrev Selector (I : Type*) := (n : ℕ) → (Fin n → Claim I → ℚ) → Comparison I

def audit (s : Selector I) : Audit (Claim I) := fun n h => (s n h).test

def violation (s : Selector I) (P : Market (Claim I) ℚ) (n : ℕ) :=
  (s n (fun d => P d.val)).reversal (P n)

variable {W : WorldStream World} {P : Market (Claim I) ℚ}
  {cost : World → I → Option ℕ} (base : ℕ → Policy (Claim I)) (choose : ℕ → Selector I)

/-- Every registered comparison policy has a bound on the entire prefix sum. -/
theorem bounded_reversals (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base (fun i => audit (choose i)) W (paid cost) P) (k : ℕ) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1), violation (choose k) P n ^ 2 ≤ C := by
  have b := bounded base (fun i => audit (choose i)) live li k
    (fun n w _ => Comparison.valid _ cost w)
  simpa only [selected, audit, Comparison.squared, violation] using b

section Finite

variable [DecidableEq I] {fp : Existence.FiniteProjectionStream W (paid cost)} {N : ℕ}

/-- A bound that can be applied before a run is complete. The charge starts
at activation, when the chosen critic enters the trading firm. -/
theorem prefix_reversals (live : (W.atDay N).Nonempty)
    (ok : CheckedThrough fp (bank base (fun i => audit (choose i))) P N) (k : ℕ) :
    (∑ n ∈ Finset.range (N+1),
      if 2*k ≤ n then violation (choose k) P n ^ 2 else 0) < 12 * 4^k := by
  have h := checked_loss base (fun i => audit (choose i)) ok live k
    (fun _ _ w _ => Comparison.valid _ cost w)
  simpa only [activeLoss, selected, audit, Comparison.squared, violation] using h

/-- Number of reversals of size at least ε after activation, through N. -/
def mistakes (s : Selector I) (P : Market (Claim I) ℚ) (start N : ℕ) (ε : ℚ) : ℕ :=
  ((Finset.range (N+1)).filter (fun n => start ≤ n ∧ ε ≤ violation s P n)).card

/-- An explicit count bound. This estimates how often reversals may occur,
without specifying their last date. -/
theorem count_bound (live : (W.atDay N).Nonempty)
    (ok : CheckedThrough fp (bank base (fun i => audit (choose i))) P N) (k : ℕ)
    {ε : ℚ} (he : 0 < ε) :
    (mistakes (choose k) P (2*k) N ε : ℚ) * ε^2 < 12 * 4^k := by
  apply lt_of_le_of_lt _ (prefix_reversals base choose live ok k)
  unfold mistakes
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases h : 2*k ≤ n
  · simp only [h, true_and, ↓reduceIte]
    split
    · rename_i big
      exact pow_le_pow_left₀ he.le big 2
    · exact sq_nonneg _
  · simp [h]

end Finite

/-- Any fixed positive reversal size can be exceeded only finitely many times.
The cutoff may depend on the policy, the market, and the tolerance. -/
theorem eventually_ordered (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base (fun i => audit (choose i)) W (paid cost) P) (k : ℕ)
    {ε : ℚ} (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, violation (choose k) P n ≤ ε := by
  obtain ⟨C, cap⟩ := bounded_reversals base choose live li k
  by_contra! often
  let f (n : ℕ) := violation (choose k) P n ^ 2
  have many (j : ℕ) : ∃ N, (j : ℚ) * ε^2 ≤ ∑ n ∈ Finset.range (N+1), f n := by
    induction j with
    | zero => exact ⟨0, by simpa using (sq_nonneg (violation (choose k) P 0))⟩
    | succ j ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hn, big⟩ := often (N+1)
      refine ⟨n, ?_⟩
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      apply add_le_add
      · exact hN.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hn) (fun i _ _ => sq_nonneg _))
      · exact pow_le_pow_left₀ he.le big.le 2
  obtain ⟨j, hj⟩ := exists_nat_gt (C / ε^2)
  obtain ⟨N, hN⟩ := many j
  exact ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hj).not_ge (hN.trans (cap N))

end Rati.LogicalInduction.SearchDeadline
