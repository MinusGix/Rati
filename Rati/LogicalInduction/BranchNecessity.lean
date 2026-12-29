/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchReserves

/-!
# Recovering the two reserves from any protected price rule

After the price path is fixed, buy the more profitable normalized side
each night. This is a test schedule, with one step of hindsight. The
product through the previous night depends only on the prices observed
so far. Divide the gross wealth budget by this product, and split it at
the current price. The result is an *online* reserve certificate.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}

private def ratio (x : Path) (n : ℕ) (p v : R) (b : Bool) : R :=
  frac x n v b / frac x n p b

private def best (x : Path) (n : ℕ) (p v : R) : Bool :=
  decide (ratio x n p v false ≤ ratio x n p v true)

private noncomputable def buys (x : Path) (P : Market Unit R) : Trader Unit R :=
  fun i => bet x i (P i ()) (best x i (P i ()) (P (i+1) ()))

private theorem factor (pos : ∀ b, 0 < frac x n (P n ()) b) (b : Bool) :
    frac x n (P (n+1) ()) b ≤ frac x n (P n ()) b * (1 + tick P n (buys x P n)) := by
  let p := P n ()
  let v := P (n+1) ()
  have high : ratio x n p v b ≤ ratio x n p v (best x n p v) := by
    unfold best
    cases b <;> by_cases h : ratio x n p v false ≤ ratio x n p v true <;>
      simp [h, le_of_not_ge]
  have eq : ratio x n p v (best x n p v) = 1 + tick P n (buys x P n) := by
    rw [tick_eq, ratio, div_eq_iff (pos _).ne', mul_comm]
    exact (bet_eq (pos _) v).symm
  rw [mul_comm, ← div_le_iff₀ (pos b)]
  exact high.trans_eq eq

private theorem up (pos : ∀ b, 0 < frac x n (P n ()) b) :
    0 ≤ tick P n (buys x P n) := by
  have h := add_le_add (factor pos true) (factor pos false)
  rw [frac_sum, ← add_mul, frac_sum, one_mul] at h
  linarith

private theorem value_pos (pos : ∀ i b, 0 < frac x i (P i ()) b) (n : ℕ) :
    0 < capital P (buys x P) n :=
  Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg zero_lt_one (up (pos j))

private theorem unit_reserve (cap : WealthAt (stream R x) payoff P 0 (G - 1))
    (pos : ∀ i b, 0 < frac x i (P i ()) b) (n : ℕ) (b : Bool) :
    1 ≤ (G / capital P (buys x P) n) * frac x n (P n ()) b := by
  let q := bet x n (P n ()) b
  let Q := fun i => if i = n then q else buys x P i
  have legal (i : ℕ) (_ : i ≤ n) : UnitRisk (stream R x) payoff P i (Q i) := by
    unfold Q
    split
    · subst i; exact bet_unit (pos _ b)
    exact bet_unit (pos _ _)
  have inc (i : ℕ) (hi : i < n) : 0 ≤ tick P i (Q i) := by
    rw [show Q i = buys x P i from ite_eq_right hi.ne]
    exact up (pos i)
  have eq : capital P Q n = capital P (buys x P) n := by
    unfold capital
    exact Finset.prod_congr rfl fun i hi => by
      rw [show Q i = buys x P i from ite_eq_right (Finset.mem_range.mp hi).ne]
  have limit := GrowthAt.of_wealth cap n (Nat.zero_le _) Q
    (fun i hi => (Nat.not_lt_zero _ hi).elim) legal inc _ (endpoint_live R x n b)
  rw [eq, gross_eq, add_sub_cancel, show Q n = q from ite_eq_left rfl, mul_comm] at limit
  have h := (le_div_iff₀ (value_pos pos n)).mpr limit
  rw [mul_comm, ← frac_full (R := R) x n b, ← bet_eq (pos n b)]
  exact mul_le_mul_of_nonneg_left h (pos n b).le

private noncomputable def budget (M : Rule (Unit → R)) (G : R) : Rule (Bool → R) :=
  fun x n b => (G / capital (M x) (buys x (M x)) n) * frac x n (M x n ()) b

omit [IsStrictOrderedRing R] in
private theorem budget_online (online : Online M) (G : R) : Online (budget M G) := by
  intro x y n h
  have eq (i) (hi : i ≤ n) : M x i = M y i := online x y _ (h.mono hi)
  have sum : capital (M x) (buys x (M x)) n = capital (M y) (buys y (M y)) n := by
    unfold capital
    refine Finset.prod_congr rfl fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    unfold tick buys best ratio bet frac
    rw [eq i lt.le, eq (i+1) lt, center_online R x y i (h.mono lt.le)]
  unfold budget frac
  rw [sum, eq n le_rfl, center_online R x y n h]

theorem Finance.reserves (fin : Finance S G) : ∃ A, Reserves S A G := by
  obtain ⟨M, online, cap⟩ := fin
  have one (x) (hx : x ∈ S) : 1 ≤ G := by
    have h := cap x hx 0 (fun i hi => (Nat.not_lt_zero _ hi).elim) 0
      (fun i _ w _ => by simp [worldProfit, dayProfit]) _ (possible R x 0)
    simpa [worldProfit, dayProfit] using h
  have pos (x) (hx : x ∈ S) := frac_pos (cap x hx) (one x hx)
  refine ⟨budget M G, budget_online online G,
    fun x hx => unit_reserve (cap x hx) (pos x hx), ?_, ?_⟩
  · intro x hx i b
    have h := factor (pos x hx i) b
    have g := zero_lt_one.trans_le (one x hx)
    have f := add_pos_of_pos_of_nonneg zero_lt_one (up (pos x hx i))
    have c := value_pos (pos x hx) i
    unfold budget
    rw [pull_frac, capital_succ]
    field_simp
    linarith
  intro x _
  simp only [total, budget, capital_zero, div_one, ← mul_add, frac_sum, mul_one, le_refl]

/-- An exact characterization for any gross wealth budget on any family.
The reserve inequalities are linear and involve only adjacent prefixes. -/
theorem finance_iff : Finance S G ↔ ∃ A, Reserves S A G :=
  ⟨Finance.reserves, fun ⟨_, h⟩ => h.finance⟩

end Rati.LogicalInduction.Branching.Odds
