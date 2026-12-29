/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchEndpointRuns
import Rati.LogicalInduction.BranchEffective

/-!
# The rational endpoint for a path known in advance

Over ℚ, six units suffice on a singleton exactly if the path has bounded
run lengths or is eventually constant. For long runs, all available wealth
is required at every date. The resulting exact recurrence preserves a
common denominator. A long enough run then forces a reserve to be exactly
five, so that bit can never change again.

The path marking perfect squares is primitive recursive. On this path no
rational market can guarantee the endpoint, even with full foreknowledge.
-/

namespace Rati.LogicalInduction.Branching.Odds.Endpoint

variable {x : Path} {S : Set Path} {A : Rule (Bool → ℚ)}

private def gap (a : Bool → ℚ) (b : Bool) := 5 - a b

private theorem range_gap (cert : Reserves S A 6) (hx : x ∈ S)
    (runs : LongRuns x) (n : ℕ) (b : Bool) :
    0 ≤ gap (A x n) b ∧ gap (A x n) b ≤ 4 := by
  have ht := tight cert hx runs n
  rw [total_eq _ b] at ht
  unfold gap
  constructor <;> linarith [cert.unit x hx n b, cert.unit x hx n (!b)]

private theorem step (cert : Reserves S A 6) (hx : x ∈ S)
    (runs : LongRuns x) (n : ℕ) (b : Bool) :
    gap (A x (n+1)) b = 4 * gap (A x n) b - if x n = b then 0 else 12 := by
  have sum := (pull_total (x n) (A x (n+1))).trans (tight cert hx runs (n+1))
  have now := tight cert hx runs n
  rw [total_eq _ b] at sum now
  have eq : pull (x n) (A x (n+1)) b = A x n b := by
    linarith [cert.carry x hx n b, cert.carry x hx n (!b)]
  rw [pull, tight cert hx runs (n+1)] at eq
  unfold gap
  by_cases hit : x n = b
  · rw [ite_eq_left hit.symm] at eq
    rw [ite_eq_left hit]
    linarith
  · rw [ite_eq_right (Ne.symm hit)] at eq
    rw [ite_eq_right hit]
    linarith

/-- Multiplication by the denominator of the initial gap clears both
coordinates at every later date. No denominator bound is assumed. -/
private theorem integer_gaps (cert : Reserves S A 6) (hx : x ∈ S) (runs : LongRuns x) :
    ∃ d : ℕ, 0 < d ∧ ∀ n b, ∃ z : ℤ, (d : ℚ) * gap (A x n) b = z := by
  let t := gap (A x 0) false
  let d := t.den
  refine ⟨d, t.den_pos, fun n b => ?_⟩
  induction n with
  | zero =>
    cases b with
    | false => exact ⟨t.num, t.den_mul_eq_num⟩
    | true =>
      have eq : gap (A x 0) true = 4 - t := by
        have h := tight cert hx runs 0
        unfold total at h
        unfold t gap
        linarith
      refine ⟨4*(d:ℤ) - t.num, ?_⟩
      rw [eq, mul_sub, show (d:ℚ) * t = t.num from t.den_mul_eq_num]
      push_cast
      ring
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    rw [step cert hx runs]
    split
    · refine ⟨4*z, ?_⟩
      push_cast
      linarith
    · refine ⟨4*z - 12*(d:ℤ), ?_⟩
      push_cast
      linarith

/-- Within any family admitting a six-unit certificate, each path with
arbitrarily long runs must eventually stop changing. -/
theorem must_stop (h : Finance S (6 : ℚ)) (hx : x ∈ S) (runs : LongRuns x) :
    EventuallyConstant x := by
  obtain ⟨A, cert⟩ := h.reserves
  obtain ⟨d, hd, integer⟩ := integer_gaps cert hx runs
  obtain ⟨n, b, run⟩ := runs (4*d+1)
  have zero : gap (A x n) b = 0 := by
    by_contra ne
    obtain ⟨z, hz⟩ := integer n b
    have pos : 0 < z := by
      apply Int.cast_pos (R := ℚ) |>.mp
      rw [← hz]
      exact mul_pos (by positivity) ((range_gap cert hx runs n b).1.lt_of_ne (Ne.symm ne))
    have grow (j : ℕ) (hj : j ≤ 4*d+1) :
        (j : ℚ) + 1 ≤ d * gap (A x (n+j)) b := by
      induction j with
      | zero =>
        rw [Nat.add_zero, hz, Nat.cast_zero, zero_add]
        exact_mod_cast (show 1 ≤ z by omega)
      | succ j ih =>
        rw [← Nat.add_assoc, step cert hx runs, ite_eq_left (run j hj)]
        push_cast
        linarith [ih (Nat.le_of_succ_le hj), Nat.cast_nonneg (α := ℚ) j]
    have high := grow (4*d+1) le_rfl
    have low := mul_le_mul_of_nonneg_left
      (range_gap cert hx runs (n+(4*d+1)) b).2 (Nat.cast_nonneg (α := ℚ) d)
    push_cast at high
    linarith
  have forces (i : ℕ) (hi : gap (A x i) b = 0) :
      x i = b ∧ gap (A x (i+1)) b = 0 := by
    have eq := step cert hx runs i b
    rw [hi] at eq
    split at eq
    · exact ⟨by assumption, by linarith⟩
    · linarith [(range_gap cert hx runs (i+1) b).1]
  have stays (i : ℕ) (hi : n ≤ i) : gap (A x i) b = 0 := by
    induction hi with
    | refl => exact zero
    | step _ ih => exact (forces _ ih).2
  exact ⟨n, b, fun i hi => (forces i (stays i hi)).1⟩

/-- Exact classification at six over the rationals. -/
theorem singleton_iff (x : Path) :
    Finance {x} (6 : ℚ) ↔ ¬ LongRuns x ∨ EventuallyConstant x := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun nn => must_stop h (Set.mem_singleton _) (not_not.mp nn)
  · rintro (bounded | constant)
    · obtain ⟨G, lt, h⟩ := (below_iff ℚ x).mpr bounded
      obtain ⟨U, cert⟩ := h.reserves
      exact finance_iff.mpr ⟨U, { cert with start := fun y hy => (cert.start y hy).trans lt.le }⟩
    · exact constant_finance ℚ constant

/-- The signal is true exactly on perfect squares, including zero. -/
def squares : Path := fun n => Nat.sqrt n * Nat.sqrt n == n

theorem squares_primrec : Primrec squares :=
  Primrec.beq.comp (Primrec.nat_mul.comp Primrec.nat_sqrt Primrec.nat_sqrt) .id

theorem squares_computable : Computable squares := squares_primrec.to_comp

@[simp] theorem square_hit (k : ℕ) : squares (k*k) = true := by
  simp [squares, Nat.sqrt_eq]

theorem between_squares (k i : ℕ) (hi : i < k) :
    squares (k*k+1+i) = false := by
  let n := k*k+1+i
  have ne : Nat.sqrt n * Nat.sqrt n ≠ n := by
    rcases le_or_gt (Nat.sqrt n) k with h | h
    · have le := Nat.mul_le_mul h h
      unfold n at *
      omega
    · have le := Nat.mul_le_mul h h
      change (k+1)*(k+1) ≤ Nat.sqrt n * Nat.sqrt n at le
      unfold n at *
      nlinarith
  exact beq_eq_false_iff_ne.mpr ne

theorem squares_runs : LongRuns squares :=
  fun k => ⟨k*k+1, false, between_squares k⟩

theorem squares_not_constant : ¬ EventuallyConstant squares := by
  rintro ⟨n, b, h⟩
  have lt : n < (n+1)*(n+1) := by nlinarith
  have yes := h _ lt.le
  rw [square_hit] at yes
  have no := h ((n+1)*(n+1)+1+0) (by omega)
  rw [between_squares _ _ (Nat.succ_pos _)] at no
  exact Bool.noConfusion (yes.trans no.symm)

/-- Six units cannot be attained at rational prices, even though the path
is both known and computable. -/
theorem squares_not_financed : ¬ Finance {squares} (6 : ℚ) :=
  fun h => squares_not_constant (must_stop h (Set.mem_singleton _) squares_runs)

/-- Equivalently, even an offline rational market fails the five-unit net
profit cap when the trader may risk one unit. -/
theorem squares_offline (P : Market Unit ℚ) :
    ¬ Universal.WealthAt (stream ℚ squares) Universal.Interval.payoff P 0 5 := by
  intro h
  apply squares_not_financed
  refine ⟨fun _ => P, fun _ _ _ _ => rfl, ?_⟩
  intro y hy
  obtain rfl : y = squares := hy
  norm_num
  exact h

end Rati.LogicalInduction.Branching.Odds.Endpoint
