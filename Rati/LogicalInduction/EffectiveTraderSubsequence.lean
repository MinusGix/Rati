/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderValue
import Rati.LogicalInduction.UniversalSums

/-!
# Computable subsequences and unbounded stakes

For a nonnegative cost sequence, a computable unbounded nonnegative stake
can have bounded total cost exactly when a computable increasing selection
of dates witnesses geometrically small costs. The costs themselves need
not be computable. In the extraction direction, the only information about
them used by the search is a single rational bound on the total.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal

open Finset
open scoped Groups.Program
open Groups.Program (mul_prim le_prim)

/-- Computably selected dates whose costs are at most four to the negative index. -/
def Fast (d : ℕ → ℚ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ StrictMono f ∧ ∀ k, d (f k) ≤ (1 / 2 : ℚ) ^ (2 * k)

variable {a d : ℕ → ℚ}

private theorem pow_prim (x : ℚ) : Primrec fun k : ℕ => x ^ k := by
  refine (Primrec.nat_rec₁ (1 : ℚ) (mul_prim.comp₂ Primrec₂.right (Primrec₂.const x))).of_eq ?_
  intro k
  induction k with
  | zero => exact (pow_zero x).symm
  | succ k ih => rw [pow_succ, ← ih]

theorem rate_prim : Primrec fun k : ℕ => (1 / 2 : ℚ) ^ (2 * k) :=
  (pow_prim _).comp (Primrec.nat_mul.comp (.const 2) .id)

open Computable in
theorem select_re {p : ℕ → ℕ → Prop} (test : REPred fun x : ℕ × ℕ => p x.1 x.2)
    (often : ∀ k m, ∃ n ≥ m, p k n) :
    ∃ f : ℕ → ℕ, Computable f ∧ StrictMono f ∧ ∀ k, p k (f k) := by
  have late : REPred fun x : (ℕ × ℕ) × ℕ => x.1.2 ≤ x.2 :=
    re_comp (PrimrecPred.computablePred Primrec.nat_le).to_re ((snd.comp fst).pair snd)
  have hit : REPred fun x : (ℕ × ℕ) × ℕ => p x.1.1 x.2 :=
    re_comp (p := fun x : ℕ × ℕ => p x.1 x.2) test ((fst.comp fst).pair snd)
  obtain ⟨next, comp, spec⟩ := choose_re (p := fun x : ℕ × ℕ => fun n => x.2 ≤ n ∧ p x.1 n)
    (re_and late hit) (fun x => often x.1 x.2)
  let f (k : ℕ) := Nat.rec (motive := fun _ => ℕ) (next (0, 0))
    (fun i n => next (i + 1, n + 1)) k
  have step : Computable₂ fun _ : ℕ => fun u : ℕ × ℕ => next (u.1 + 1, u.2 + 1) :=
    comp.comp ((succ.comp (fst.comp snd)).pair (succ.comp (snd.comp snd)))
  refine ⟨f, nat_rec Computable.id (const _) step, strictMono_nat_of_lt_succ ?_, ?_⟩
  · exact fun k => (spec (k + 1, f k + 1)).1
  intro k
  cases k with
  | zero => exact (spec (0, 0)).2
  | succ k => exact (spec (k + 1, f k + 1)).2

private theorem high_late (unbounded : ¬ ∃ B : ℚ, ∀ n, a n ≤ B) (B : ℚ) (m : ℕ) :
    ∃ n ≥ m, B < a n := by
  induction m generalizing B with
  | zero =>
    by_contra! cap
    exact unbounded ⟨B, fun n => cap n (Nat.zero_le _)⟩
  | succ m ih =>
    obtain ⟨n, le, high⟩ := ih (max B (a m))
    have ne : m ≠ n := fun eq => (le_max_right B (a m)).not_gt (eq ▸ high)
    exact ⟨n, lt_of_le_of_ne le ne, (le_max_left ..).trans_lt high⟩

open Computable in
/-- Search for a stake large enough that the total budget forces a small cost. -/
theorem fast_of_unbounded (comp : Computable a) (nn : ∀ n, 0 ≤ a n)
    (cost : FiniteCost (fun n => a n * d n)) (unbounded : ¬ ∃ B : ℚ, ∀ n, a n ≤ B) :
    Fast d := by
  obtain ⟨C, cap⟩ := cost.2
  have each (n : ℕ) : a n * d n ≤ C :=
    (single_le_sum (f := fun i => a i * d i) (fun i _ => cost.1 i)
      (mem_range.mpr (Nat.lt_succ_self n))).trans (cap _)
  let p (k n : ℕ) := C < a n * (1 / 2 : ℚ) ^ (2 * k)
  have test : REPred fun x : ℕ × ℕ => p x.1 x.2 :=
    re_comp (p := fun x : ℚ × ℚ => ¬ x.1 ≤ x.2)
      (PrimrecPred.computablePred le_prim.not).to_re
      ((mul_prim.to_comp.comp (comp.comp snd) (rate_prim.to_comp.comp fst)).pair (const C))
      |>.of_eq fun _ => not_le
  have often (k m : ℕ) : ∃ n ≥ m, p k n := by
    obtain ⟨n, le, high⟩ := high_late unbounded (C / (1 / 2 : ℚ) ^ (2 * k)) m
    exact ⟨n, le, (div_lt_iff₀ (by positivity)).mp high⟩
  obtain ⟨f, cf, inc, big⟩ := select_re test often
  exact ⟨f, cf, inc, fun k => (lt_of_mul_lt_mul_left
    ((each (f k)).trans_lt (big k)) (nn _)).le⟩

private def pulse (f : ℕ → ℕ) (n k : ℕ) : ℚ :=
  if f k = n then 2 ^ k else 0

private def stakes (f : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), pulse f n k

variable {f : ℕ → ℕ}

open Computable in
private theorem stakes_computable (comp : Computable f) : Computable (stakes f) := by
  have same : Computable fun p : ℕ × ℕ => decide (f p.2 = p.1) :=
    (PrimrecPred.decide (Primrec.eq (α := ℕ))).to_comp.comp ((comp.comp snd).pair fst)
  have term : Computable₂ (pulse f) :=
    (same.cond ((pow_prim 2).to_comp.comp snd) (const 0)).of_eq
      fun p => Bool.cond_decide (f p.2 = p.1) _ _
  exact sum_computable term succ

private theorem pulse_nn (f : ℕ → ℕ) (n k : ℕ) : 0 ≤ pulse f n k := by
  unfold pulse
  split <;> positivity

private theorem geometric (N : ℕ) : ∑ k ∈ range N, (1 / 2 : ℚ) ^ k ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ, ← sum_mul]
    linarith

private theorem stakes_cost (nn : ∀ n, 0 ≤ d n)
    (small : ∀ k, d (f k) ≤ (1 / 2 : ℚ) ^ (2 * k)) :
    FiniteCost fun n => stakes f n * d n := by
  refine ⟨fun n => mul_nonneg (sum_nonneg fun k _ => pulse_nn f n k) (nn _), 2, fun N => ?_⟩
  calc
    ∑ n ∈ range N, stakes f n * d n
        ≤ ∑ n ∈ range N, (∑ k ∈ range N, pulse f n k) * d n :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hn))
          (fun k _ _ => pulse_nn f n k)) (nn n)
    _ = ∑ k ∈ range N, ∑ n ∈ range N, pulse f n k * d n := by
      simp_rw [sum_mul]
      exact sum_comm
    _ ≤ ∑ k ∈ range N, (1 / 2 : ℚ) ^ k := by
      refine sum_le_sum fun k _ => ?_
      simp only [pulse, ite_mul, zero_mul, sum_ite_eq]
      split
      · calc
          (2 : ℚ) ^ k * d (f k) ≤ 2 ^ k * (1 / 2 : ℚ) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left (small k) (by positivity)
          _ = (1 / 2 : ℚ) ^ k := by rw [pow_mul, ← mul_pow]; norm_num
      · positivity
    _ ≤ 2 := geometric N

/-- At each selected date the computable stake is at least two to the
selection index. It can be computed by scanning only up to today's index. -/
theorem Fast.unbounded (fast : Fast d) (nn : ∀ n, 0 ≤ d n) :
    ∃ a : ℕ → ℚ, Computable a ∧ (∀ n, 0 ≤ a n) ∧ FiniteCost (fun n => a n * d n) ∧
      ¬ ∃ B : ℚ, ∀ n, a n ≤ B := by
  obtain ⟨f, comp, inc, small⟩ := fast
  refine ⟨stakes f, stakes_computable comp, fun n => sum_nonneg (fun k _ => pulse_nn f n k),
    stakes_cost nn small, ?_⟩
  rintro ⟨B, bound⟩
  obtain ⟨k, high⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℚ) < 2)
  have le : pulse f (f k) k ≤ stakes f (f k) :=
    single_le_sum (fun i _ => pulse_nn f (f k) i)
      (mem_range.mpr (Nat.lt_succ_of_le (inc.id_le k)))
  exact high.not_ge ((by simpa [pulse] using le : (2 : ℚ) ^ k ≤ stakes f (f k)).trans
    (bound (f k)))

/-- A computable stake of finite total cost must be bounded exactly when
there is no computable fast subsequence of costs. -/
theorem bounded_iff_not_fast (nn : ∀ n, 0 ≤ d n) :
    (∀ a : ℕ → ℚ, Computable a → (∀ n, 0 ≤ a n) →
      FiniteCost (fun n => a n * d n) → ∃ B : ℚ, ∀ n, a n ≤ B) ↔ ¬ Fast d := by
  constructor
  · intro bounded fast
    obtain ⟨a, comp, pos, cost, fail⟩ := fast.unbounded nn
    exact fail (bounded a comp pos cost)
  intro slow a comp pos cost
  by_contra fail
  exact slow (fast_of_unbounded comp pos cost fail)

open Computable in
/-- A recognizer for small costs suffices to extract fast dates, even if
the values of the costs cannot be computed exactly. -/
theorem fast_of_small_re (test : REPred fun p : ℕ × ℚ => d p.1 < p.2)
    (small : ∀ ε : ℚ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, d n ≤ ε) : Fast d := by
  let p (k n : ℕ) := d n < (1 / 2 : ℚ) ^ (2 * k)
  have witness : REPred (fun x : ℕ × ℕ => p x.1 x.2) :=
    re_comp (p := fun v : ℕ × ℚ => d v.1 < v.2)
      (f := fun x : ℕ × ℕ => (x.2, (1 / 2 : ℚ) ^ (2 * x.1)))
      test (snd.pair (rate_prim.to_comp.comp fst))
  have often (k m : ℕ) : ∃ n ≥ m, p k n := by
    have pos : 0 < (1 / 2 : ℚ) ^ (2 * k) := by positivity
    obtain ⟨n, late, cheap⟩ := small _ (half_pos pos) m
    exact ⟨n, late, cheap.trans_lt (half_lt_self pos)⟩
  obtain ⟨f, comp, inc, cheap⟩ := select_re witness often
  exact ⟨f, comp, inc, fun k => (cheap k).le⟩

open Computable in
theorem fast_of_arbitrarily_small (comp : Computable d)
    (small : ∀ ε : ℚ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, d n ≤ ε) : Fast d := by
  have test : REPred (fun p : ℕ × ℚ => d p.1 < p.2) :=
    (re_comp (p := fun x : ℚ × ℚ => ¬ x.1 ≤ x.2)
      (f := fun p : ℕ × ℚ => (p.2, d p.1))
      (PrimrecPred.computablePred le_prim.not).to_re (snd.pair (comp.comp fst))).of_eq
      fun _ => not_le
  exact fast_of_small_re test small

theorem fast_of_computable (comp : Computable d) (cost : FiniteCost d) : Fast d := by
  apply fast_of_arbitrarily_small comp
  intro ε pos m
  obtain ⟨n, late, small⟩ := cost.small m pos
  exact ⟨n, late, small n le_rfl⟩

theorem Fast.arbitrarily_small (fast : Fast d) (ε : ℚ) (pos : 0 < ε) (m : ℕ) :
    ∃ n ≥ m, d n ≤ ε := by
  obtain ⟨f, _, inc, cheap⟩ := fast
  obtain ⟨k, lt⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1 / 2 : ℚ) < 1)
  let t := max k m
  have large : k ≤ 2 * t := by omega
  exact ⟨f t, (le_max_right k m).trans (inc.id_le _),
    (cheap t).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) large).trans lt.le)⟩

/-- For computable costs the only obstruction is a uniform positive lower
bound beyond some date. -/
theorem not_fast_iff_lower_bound (comp : Computable d) :
    ¬ Fast d ↔ ∃ ε : ℚ, 0 < ε ∧ ∃ m : ℕ, ∀ n ≥ m, ε < d n := by
  constructor
  · intro slow
    by_contra! small
    exact slow (fast_of_arbitrarily_small comp small)
  rintro ⟨ε, pos, m, low⟩ fast
  obtain ⟨n, late, le⟩ := fast.arbitrarily_small ε pos m
  exact (low n late).not_ge le

end Rati.LogicalInduction.Universal.Effective.Diagonal
