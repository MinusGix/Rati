/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchEndpointSharpPrediction

/-!
# Exactly multiplying a singleton's wealth budget by the cost of mistakes

At every prefix one more mistake can start a constant continuation on the
opposite bit. While `k` mistakes remain, the reserve for doing so must be at
least `5^k`. Along the central path there are always `d` mistakes left. The
reserve on its other side must be at least as large as that lower bound too.

Conversely, multiply a reserve certificate on the central path by `5^d`
and switch to reserves in the ratio five to one after the first deviation.
-/

namespace Rati.LogicalInduction.Branching.Odds.Endpoint

variable {x y z : Path} {n m d k : ℕ}

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {G B : R} {A : Rule (Bool → R)}

private theorem constant_side [Archimedean R] {S : Set Path}
    (cert : Reserves S A G) (hz : z ∈ S) {b : Bool} (tail : ∀ i ≥ n, z i = b)
    (other : ∀ i > n, B ≤ A z i (!b)) : 5*B ≤ A z n b := by
  by_contra! low
  let δ := (5*B - A z n b) / 7
  have pos : 0 < δ := by unfold δ; linarith
  have step (i : ℕ) :
      7 * A z (n+(i+1)) b + 5*B ≤ 8 * A z (n+i) b := by
    have h := cert.carry z hz (n+i) b
    rw [pull, tail _ (Nat.le_add_right ..), ite_eq_left rfl,
      total_eq _ b, Nat.add_assoc n i] at h
    linarith [other (n+(i+1)) (by omega)]
  have drop (i : ℕ) : A z (n+i) b + i * δ ≤ A z n b := by
    induction i with
    | zero => simp
    | succ i ih =>
      have nn := mul_nonneg (Nat.cast_nonneg (α := R) i) pos.le
      have eq : 7 * δ = 5*B - A z n b := by unfold δ; ring
      push_cast
      linarith [step i]
  obtain ⟨i, hi⟩ := exists_nat_gt (A z n b / δ)
  linarith [(div_lt_iff₀ pos).mp hi, drop i, cert.unit z hz (n+i) b]

/-- The option to be wrong now and then switch `k-1` more times. -/
theorem opposite [Archimedean R] (cert : Reserves (family x d) A G)
    (k : ℕ) (hy : y ∈ family x d) (n : ℕ) (room : errors (follow x) y n + k ≤ d) :
    (5:R)^k ≤ A y n (!(follow x y n)) := by
  induction k generalizing n y with
  | zero =>
    rw [pow_zero]
    exact cert.unit _ hy _ _
  | succ k ih =>
    obtain ⟨z, hz, same, tail, later⟩ := deviate (x := x) (y := y) (d := d) (n := n)
      (by omega)
    have lo (i : ℕ) (hi : n < i) : (5:R)^k ≤ A z i (!(!(follow x y n))) := by
      obtain ⟨eq, cost⟩ := later i hi
      rw [← eq]
      exact ih hz i (by rw [cost]; omega)
    have high := constant_side cert hz tail lo
    rw [cert.online z y n same] at high
    rw [pow_succ, mul_comm]
    exact high

theorem both [Archimedean R] (cert : Reserves (family x d) A G) (n : ℕ) (b : Bool) :
    (5:R)^d ≤ A x n b := by
  have hx := member x d
  have other (i : ℕ) : (5:R)^d ≤ A x i (!(x i)) := by
    have h := opposite cert d hx i (by simp [hit_zero])
    rwa [follow_on (Same.refl x i)] at h
  have weak (i : ℕ) : (5:R)^d ≤ total (A x i) := by
    rw [total_eq _ (x i)]
    linarith [other i, cert.unit x hx i (x i)]
  have carry (i : ℕ) : 5 * total (A x (i+1)) / 8 ≤ A x i (x i) := by
    have h := cert.carry x hx i (x i)
    rw [pull, ite_eq_left rfl] at h
    linarith [cert.unit x hx (i+1) (x i)]
  rcases Bool.eq_or_eq_not b (x n) with rfl | rfl
  · have h := carry n
    rw [total_eq _ (x (n+1))] at h
    linarith [other (n+1), carry (n+1), weak (n+1+1),
      show (0:R) ≤ 5^d by positivity]
  · exact other n

/-- Restrict to the central path and divide by the compulsory reserves. -/
theorem deflate [Archimedean R] (h : Finance (family x d) G) :
    Finance {x} (G / (5:R)^d) := by
  obtain ⟨A, cert⟩ := h.reserves
  let U : Rule (Bool → R) := fun _ n b => A x n b / 5^d
  have pos : (0:R) < 5^d := by positivity
  apply Reserves.finance (A := U)
  constructor
  · exact fun _ _ _ _ => rfl
  · intro _ _ n b
    exact (le_div_iff₀ pos).mpr (by simpa using both cert n b)
  · intro y hy n b
    have eq : y = x := hy
    subst y
    refine le_trans ?_ (div_le_div_of_nonneg_right (cert.carry x (member x d) n b) pos.le)
    simp only [U, pull, total]
    exact le_of_eq (by ring)
  · intro _ _
    unfold U total
    rw [← add_div]
    exact div_le_div_of_nonneg_right (cert.start x (member x d)) pos.le

private def after (j : Bool) (p : R) (b : Bool) := if j = b then 5*p else p

private theorem steady (j : Bool) (p : R) : pull j (after j p) = after j p := by
  funext b
  cases j <;> cases b <;> simp [pull, total, after] <;> ring

/-- Increase the wealth allocation uniformly along `x`. Once a deviation
reveals both the first wrong prediction and the next prediction, use the
new reserve ratio five to one, shrinking by five at every further error. -/
theorem inflate (d : ℕ) (h : Finance {x} G) :
    Finance (family x d) (G * (5:R)^d) := by
  classical
  obtain ⟨A, cert⟩ := h.reserves
  let U : Rule (Bool → R) := fun y n =>
    if Same y x n then fun b => A x n b * 5^d
    else after (echo y n) (5^(d - errors (follow x) y n))
  have floor (y : Path) (n : ℕ) (b : Bool) :
      (5:R)^(d - errors (follow x) y n) ≤ U y n b := by
    unfold U
    split
    · have h₁ := pow_le_pow_right₀ (by norm_num : (1:R) ≤ 5) (Nat.sub_le d
        (errors (follow x) y n))
      exact h₁.trans (le_mul_of_one_le_left (by positivity) (cert.unit x rfl n b))
    · have nn : (0:R) ≤ 5^(d - errors (follow x) y n) := by positivity
      unfold after
      split <;> linarith
  apply Reserves.finance (A := U)
  constructor
  · intro y z n same
    have eq : Same y x n ↔ Same z x n := ⟨same.symm.trans, same.trans⟩
    simp only [U, eq, echo_online y z n same, errors_online (follow_online x) y z n same]
  · intro y _ n b
    exact (one_le_pow₀ (by norm_num : (1:R) ≤ 5)).trans (floor y n b)
  · intro y hy n b
    by_cases next : Same y x (n+1)
    · have old := next.mono (Nat.le_succ n)
      simp only [U, ite_eq_left old, ite_eq_left next, next n (Nat.lt_succ_self n)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (cert.carry x rfl n b)
        (show (0:R) ≤ 5^d by positivity))
      simp only [pull, total]
      exact le_of_eq (by ring)
    have eq : U y (n+1) = after (y n) (5^(d - errors (follow x) y (n+1))) :=
      ite_eq_right next
    rw [eq, steady, errors_succ]
    by_cases hit : follow x y n = y n
    · have off : ¬ Same y x n := fun same => next (same.next (hit.symm.trans (follow_on same)))
      have e : echo y n = y n := (follow_off off).symm.trans hit
      simp [U, off, e, hit]
    have le := hy (n+1)
    rw [errors_succ, ite_eq_right hit] at le
    refine le_trans ?_ (floor y n b)
    rw [ite_eq_right hit, show d - errors (follow x) y n =
      d - (errors (follow x) y n + 1) + 1 by omega, pow_succ]
    have nn : (0:R) ≤ 5^(d - (errors (follow x) y n + 1)) := by positivity
    unfold after
    split <;> linarith
  · intro y _
    have eq : Same y x 0 := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
    simp only [U, ite_eq_left eq, total, ← add_mul]
    exact mul_le_mul_of_nonneg_right (cert.start x rfl) (by positivity)

/-- The full feasible budget set, including the endpoint, scales by `5^d`. -/
theorem family_iff [Archimedean R] :
    Finance (family x d) G ↔ Finance {x} (G / (5:R)^d) := by
  refine ⟨deflate, fun h => ?_⟩
  simpa only [div_mul_cancel₀ _ (show (5:R)^d ≠ 0 by positivity)] using inflate d h

end Rati.LogicalInduction.Branching.Odds.Endpoint
