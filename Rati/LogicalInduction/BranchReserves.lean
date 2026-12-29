/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchOdds

/-!
# Two reserves at each public history

Normalize the current interval to `[0,1]`. Its children are `[1/8,3/8]`
and `[5/8,7/8]`. The reserves at the two child endpoints therefore
translate into two demands at the parent endpoints. Paying those demands
on each possible continuation gives an online market at the stated cost.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}

def total (a : Bool → R) : R := a true + a false

def pull (bit : Bool) (a : Bool → R) (b : Bool) : R :=
  (if b = bit then 5 else 1) * total a / 8 + a b / 4

theorem pull_total (y : Bool) (a : Bool → R) :
    total (pull y a) = total a := by
  cases y <;> simp [total, pull] <;> ring

theorem pull_mono {a a' : Bool → R} (h : ∀ b, a b ≤ a' b) (y b : Bool) :
    pull y a b ≤ pull y a' b := by
  unfold pull total
  split <;> linarith [h true, h false, h b]

/-- The required endpoint balances in parent coordinates. -/
theorem pull_frac (x : Path) (n : ℕ) (B v : R) (b : Bool) :
    pull (x n) (fun j => B * frac x (n+1) v j) b = B * frac x n v b := by
  have hr := radius_pos R n
  rw [pull, total, ← mul_add, frac_sum, mul_one]
  cases b <;> cases h : x n <;>
    simp [frac, radius_succ, center, h] <;> field_simp <;> ring

/-- A reserve certificate on a family. Its values on impossible public
histories have no constraints other than being functions of the prefix. -/
structure Reserves (S : Set Path) (A : Rule (Bool → R)) (G : R) : Prop where
  online : Online A
  unit : ∀ x ∈ S, ∀ n b, 1 ≤ A x n b
  carry : ∀ x ∈ S, ∀ n b, pull (x n) (A x (n+1)) b ≤ A x n b
  start : ∀ x ∈ S, total (A x 0) ≤ G

/-- A bound on gross wealth for an unknown path, including starting cash. -/
def Finance (S : Set Path) (G : R) : Prop :=
  ∃ M : Rule (Unit → R), Online M ∧ ∀ x ∈ S, WealthAt (stream R x) payoff (M x) 0 (G - 1)

def post (A : Rule (Bool → R)) : Rule (Unit → R) :=
  fun x n _ => center R x n +
    radius R n * ((A x n true - A x n false) / total (A x n))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem post_online (h : Online A) : Online (post A) := by
  intro x y n same
  unfold post
  rw [center_online R x y n same, h x y n same]

theorem Reserves.pos (h : Reserves S A G) (hx : x ∈ S) (n : ℕ) :
    0 < total (A x n) :=
  add_pos (zero_lt_one.trans_le (h.unit x hx n true))
    (zero_lt_one.trans_le (h.unit x hx n false))

theorem Reserves.split (h : Reserves S A G) (hx : x ∈ S) (n : ℕ) (b : Bool) :
    total (A x n) * frac x n (post A x n ()) b = A x n b := by
  have pos := h.pos hx n
  have hr := radius_pos R n
  cases b <;> simp [frac, post] <;> field_simp <;> unfold total <;> ring

theorem Reserves.next (h : Reserves S A G) (hx : x ∈ S) (n : ℕ) (b : Bool) :
    total (A x (n+1)) * frac x n (post A x (n+1) ()) b ≤
      total (A x n) * frac x n (post A x n ()) b := by
  rw [h.split hx, ← pull_frac, show (fun j =>
      total (A x (n+1)) * frac x (n+1) (post A x (n+1) ()) j) = A x (n+1)
    from funext (h.split hx (n+1))]
  exact h.carry x hx n b

/-- The product of capital already earned and total remaining reserves
cannot increase. This also covers a trader reallocating at every step. -/
theorem Reserves.wealth (h : Reserves S A G) (hx : x ∈ S) :
    WealthAt (stream R x) payoff (post A x) 0 (G - 1) := by
  have nn : 0 ≤ G - 1 := by
    have start := h.start x hx
    unfold total at start
    linarith [h.unit x hx 0 true, h.unit x hx 0 false]
  apply GrowthAt.wealth _ nn
  intro n _ Q _ risk up w hw
  have nz (i : ℕ) (hi : i ≤ n) : 0 ≤ capital (post A x) Q i :=
    Finset.prod_nonneg fun _ hj => add_nonneg zero_le_one
      (up _ ((Finset.mem_range.mp hj).trans_le hi))
  have bound (i : ℕ) (hi : i ≤ n) : capital (post A x) Q i * total (A x i) ≤ G := by
    induction i with
    | zero => simpa using h.start x hx
    | succ i ih =>
      have le : i ≤ n := Nat.le_of_succ_le hi
      have step := gross_bound (risk i le) (h.next hx i)
      rw [capital_succ, tick_eq, mul_assoc, mul_comm _ (total _)]
      exact (mul_le_mul_of_nonneg_left step (nz i le)).trans (ih le)
  have limit (b) : 1 * frac x n w b ≤ total (A x n) * frac x n (post A x n ()) b := by
    rw [one_mul, h.split hx]
    apply le_trans _ (h.unit x hx n b)
    cases b <;> linarith [frac_nn hw true, frac_nn hw false, frac_sum x n w]
  have last := gross_bound (risk n le_rfl) limit
  rw [one_mul] at last
  rw [gross_eq, add_sub_cancel]
  exact (mul_le_mul_of_nonneg_left last (nz n le_rfl)).trans (bound n le_rfl)

theorem Reserves.finance (h : Reserves S A G) : Finance S G :=
  ⟨post A, post_online h.online, fun _ hx => h.wealth hx⟩

end Rati.LogicalInduction.Branching.Odds
