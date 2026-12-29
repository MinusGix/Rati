/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchMarket
import Rati.LogicalInduction.UniversalReinvestment

/-!
# Every wrong bit lets a trader multiply capital

Interpret a quote in the upper half as a right prediction. If the bit
turns out differently, buying the actual direction at one unit of risk
returns at least a quarter of the investment by the following quote.
The schedule can select the wrong dates in advance once a path has
been fixed. This is where unrestricted protection matters.
-/

namespace Rati.LogicalInduction.Branching

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {m n : ℕ}

variable {P : Market Unit R} {K : R}

/-- A bit prediction implicit in any quote. -/
def guess (P : Market Unit R) : Rule Bool := fun x i => decide (center R x i ≤ P i ())

def readPrice (M : Rule (Unit → R)) : Rule Bool := fun x => guess (M x) x

omit [IsStrictOrderedRing R] in
theorem read_online {M : Rule (Unit → R)} (h : Online M) : Online (readPrice M) := by
  intro x y n same
  unfold readPrice guess
  rw [center_online R x y n same, h x y n same]

/-- Direct the position toward the specified child. -/
noncomputable def stake (R : Type*) [Field R] (dir : Bool) (i : ℕ) : Portfolio Unit R :=
  Finsupp.single () (if dir then (radius R i)⁻¹ else -(radius R i)⁻¹)

theorem stake_risk (wrong : guess P x n ≠ x n) :
    UnitRisk (stream R x) payoff P n (stake R (x n) n) := by
  intro w hw
  change |w - center R x n| ≤ radius R n at hw
  have h := radius_pos R n
  rw [profit_value, stake, value_single, value_single, ← mul_sub, payoff]
  cases e : x n
  · simp [guess, e] at wrong
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, inv_mul_eq_div]
    rw [← neg_div, le_div_iff₀ h]
    linarith [(abs_le.mp hw).2]
  · simp [guess, e] at wrong
    simp only [↓reduceIte, inv_mul_eq_div]
    rw [le_div_iff₀ h]
    linarith [(abs_le.mp hw).1]

theorem stake_gain (wrong : guess P x n ≠ x n) {w : R}
    (hw : w ∈ (stream R x).atDay (n + 1)) :
    1 / 4 ≤ value (payoff w) (stake R (x n) n) - value (P n) (stake R (x n) n) := by
  have h := radius_pos R n
  have far := side (Nat.lt_succ_self n) hw
  rw [stake, value_single, value_single, ← mul_sub, payoff]
  cases e : x n
  · simp [guess, e] at wrong far
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, inv_mul_eq_div]
    rw [← neg_div, le_div_iff₀ h]
    linarith
  · simp [guess, e] at wrong far
    simp only [↓reduceIte, inv_mul_eq_div]
    rw [le_div_iff₀ h]
    linarith

theorem stake_tick (wrong : guess P x n ≠ x n)
    (next : Centered ((stream R x).atDay (n + 1)) payoff (P (n + 1)) K) :
    1 / 4 ≤ tick P n (stake R (x n) n) := by
  have h := stake_gain wrong (w := P (n+1) ()) (mem (radius_pos R _).le next)
  have eq : payoff (P (n+1) ()) = P (n+1) := by funext i; cases i; rfl
  rwa [eq] at h

private noncomputable def select (x : Path) (P : Market Unit R) (m n : ℕ) :
    Trader Unit R := fun i =>
  if m ≤ i ∧ i < n ∧ guess P x i ≠ x i then stake R (x i) i else 0

private theorem capital_errors (h : WealthAt (stream R x) payoff P m K)
    {i : ℕ} (mi : m ≤ i) (hi : i ≤ n) :
    (5 / 4 : R) ^ (errors (guess P) x i - errors (guess P) x m) ≤
      capital P (select x P m n) i := by
  induction mi with
  | refl =>
    have flat (j) (hj : j ∈ Finset.range m) : select x P m n j = 0 :=
      ite_eq_right (fun h => (Finset.mem_range.mp hj).not_ge h.1)
    rw [Nat.sub_self, pow_zero, capital, Finset.prod_eq_one]
    intro j hj
    simp [flat j hj]
  | @step j mj ih =>
    have lt : j < n := hi
    have pre := ih lt.le
    have mono : Monotone (errors (guess P) x) :=
      monotone_nat_of_le_succ fun k => by rw [errors_succ]; exact Nat.le_add_right ..
    rw [capital_succ, errors_succ]
    by_cases hit : guess P x j = x j
    · have flat : select x P m n j = 0 := ite_eq_right (fun v => v.2.2 hit)
      simpa only [ite_eq_left hit, Nat.add_zero, flat, tick_zero, add_zero, mul_one] using pre
    have placed : select x P m n j = stake R (x j) j :=
      ite_eq_left ⟨mj, lt, hit⟩
    have gain := stake_tick hit (one_day_of_wealth h (Nat.le_trans mj (Nat.le_succ j)))
    rw [ite_eq_right hit, show errors (guess P) x j + 1 - errors (guess P) x m =
      errors (guess P) x j - errors (guess P) x m + 1 by have := mono mj; omega,
      pow_succ, placed]
    exact mul_le_mul pre (by linarith) (by positivity) (le_trans (by positivity) pre)

/-- Each mistake multiplies the amount the market must be prepared to pay
by at least 5/4, from the same start and with no loss in the exponent. -/
theorem mistake_cost (h : WealthAt (stream R x) payoff P m K) (hn : m ≤ n) :
    (5 / 4 : R) ^ (errors (guess P) x n - errors (guess P) x m) ≤ 1 + K := by
  let Q := select x P m n
  have late : ∀ i < m, Q i = 0 := fun _ hi => ite_eq_right (fun q => hi.not_ge q.1)
  have unit (i) (_ : i ≤ n) : UnitRisk (stream R x) payoff P i (Q i) := by
    unfold Q select
    split
    · next trade => exact stake_risk trade.2.2
    · intro w _; simp
  have up (i) (_ : i < n) : 0 ≤ tick P i (Q i) := by
    unfold Q select
    split
    · next trade =>
      have le := Nat.le_trans trade.1 (Nat.le_succ i)
      exact le_trans (by norm_num) (stake_tick trade.2.2 (one_day_of_wealth h le))
    · simp
  have lim := GrowthAt.of_wealth h n hn Q late unit up _ (possible R x n)
  have zero : Q n = 0 := ite_eq_right (fun trade => (lt_irrefl n) trade.2.1)
  rw [zero, portfolioProfit_zero, add_zero, mul_one] at lim
  exact (capital_errors h hn le_rfl).trans lim

/-- A coarse linear form convenient for converting capital budgets into
natural-number mistake bounds. -/
theorem mistake_bound (h : WealthAt (stream R x) payoff P m K)
    {d : ℕ} (large : 4 * K ≤ d) (n : ℕ) : errors (guess P) x n ≤ m + d := by
  have first := errors_le (guess P) x n
  rcases le_total n m with le | hn
  · omega
  let k := errors (guess P) x n - errors (guess P) x m
  have le : (k : R) ≤ d := by
    have bound := one_add_mul_le_pow (show (-2 : R) ≤ 1/4 by norm_num) k
    rw [show (1 : R) + 1/4 = 5/4 by norm_num] at bound
    have cap : (5/4 : R)^k ≤ 1+K := mistake_cost h hn
    linarith
  have nk : k ≤ d := by exact_mod_cast le
  have before := errors_le (guess P) x m
  unfold k at nk
  omega

theorem mistakes_of_safe [Archimedean R]
    (safe : IsLogicalInductorStream (stream R x) payoff Set.univ P) :
    ∃ d, ∀ n, errors (guess P) x n ≤ d := by
  obtain ⟨_, m, K, hk, test⟩ := growth_iff.mp safe
  obtain ⟨d, hd⟩ := exists_nat_gt (4*K)
  exact ⟨m+d, mistake_bound (test.wealth hk) hd.le⟩

end Rati.LogicalInduction.Branching
