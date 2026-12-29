/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCardinalityDyadic

/-!
# A static test for order completeness

On the dyadic language every center prices all binary subseries of the
singleton prices. Those prices decrease on the scale of 2⁻ⁿ, up to the
common depth factor. By adding finitely many subseries we can represent
every bounded cut in the field. Thus the finite-ticket existence criterion
extends to arbitrary languages exactly over order-complete Archimedean
ordered fields. The counterexample in each incomplete field has constant
evidence, unit-interval payoffs and one fixed countable set of worlds.
-/

namespace Rati.LogicalInduction.Universal.Dyadic

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p : Claim → R} {K : R} {S : Set R}

/-- The lower approximation a is below all upper bounds. Adding a tail
allowance makes it an upper bound itself. -/
private def Bracket (S : Set R) (B : R) (n : ℕ) (a : R) : Prop :=
  (∀ u ∈ upperBounds S, a ≤ u) ∧ a + B * radius R n ∈ upperBounds S

/-- Use the last digit before crossing the cut. The singleton lower bound
gives a common digit limit, and its upper bound controls the remainder. -/
private theorem next_digit (pos : 0 < K)
    (lo : ∀ n, radius R n ≤ K * p (atom n)) (hi : ∀ n, p (atom n) ≤ radius R (n + 1))
    {B : R} (scale : 1 ≤ B) {m : ℕ} (room : B * K ≤ m)
    (n : ℕ) (a : R) (ok : Bracket S B n a) :
    ∃ k : ℕ, k ≤ m ∧ Bracket S B (n + 1) (a + k * p (atom n)) := by
  classical
  have nn := nonneg_of_mul_nonneg_right ((radius_pos _).le.trans (lo n)) pos
  have reach : B * radius R n ≤ (m : R) * p (atom n) := by
    have lower := mul_le_mul_of_nonneg_left (lo n) (zero_le_one.trans scale)
    rw [← mul_assoc] at lower
    exact lower.trans (mul_le_mul_of_nonneg_right room nn)
  have high : a + m * p (atom n) ∈ upperBounds S :=
    fun _ hx => (ok.2 hx).trans (add_le_add_right reach _)
  have ex : ∃ j : ℕ, a + j * p (atom n) ∈ upperBounds S := ⟨m, high⟩
  let j := Nat.find ex
  let k := j - 1
  have lim : j ≤ m := Nat.find_min' ex high
  refine ⟨k, by unfold k; omega, fun u hu => ?_, ?_⟩
  · by_cases zero : j = 0
    · simpa [k, zero] using ok.1 u hu
    have prev := Nat.find_min ex (show k < j by unfold k; omega)
    by_contra! small
    exact prev (fun x hx => (hu hx).trans small.le)
  intro x hx
  have crossed : x ≤ a + j * p (atom n) := Nat.find_spec ex hx
  have step : (j : R) ≤ k + 1 := by exact_mod_cast (show j ≤ k + 1 by unfold k; omega)
  have small : p (atom n) ≤ B * radius R (n + 1) :=
    (hi n).trans (le_mul_of_one_le_left (radius_pos _).le scale)
  linarith only [crossed, small, mul_le_mul_of_nonneg_right step nn]

private theorem code_price (tail : ∀ x n, |p x - partialPrice p x n| ≤ radius R n)
    {m : ℕ} (d : ℕ → ℕ) (small : ∀ i, d i ≤ m) :
    ∃ z : R, ∀ n : ℕ,
      |z - ∑ i ∈ range n, (d i : R) * p (atom i)| ≤ m * radius R n := by
  let code := fun j i => decide (j < d i)
  refine ⟨∑ j ∈ range m, p (code j), fun n => ?_⟩
  have encode : (∑ i ∈ range n, (d i : R) * p (atom i)) =
      ∑ j ∈ range m, partialPrice p (code j) n := by
    simp only [partialPrice, code, decide_eq_true_eq]
    rw [sum_comm (s := range m)]
    refine sum_congr rfl fun i _ => ?_
    have eq : (range m).filter (· < d i) = range (d i) := by
      ext j
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp fun h => h.trans_le (small i)
    rw [← sum_filter, eq, sum_const, card_range, nsmul_eq_mul]
  rw [encode, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range m) fun j _ => tail (code j) n

variable [Archimedean R]

private theorem shrink {x y B : R} (pos : 0 < B)
    (near : ∀ n, x ≤ y + B * radius R n) : x ≤ y := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr h) pos)
    (by norm_num : (1 / 2 : R) < 1)
  exact (lt_div_iff₀' pos).mp hn |>.not_ge (sub_le_iff_le_add'.mpr (near n))

/-- If the singleton prices have uniform dyadic lower and upper bounds,
pricing every binary subseries with a dyadic tail error realizes every
bounded cut. The construction never passes to a completion of R. -/
theorem complete_of_series (hK : 0 < K)
    (lower : ∀ i, radius R i ≤ K * p (atom i)) (upper : ∀ i, p (atom i) ≤ radius R (i + 1))
    (tail : ∀ x n, |p x - partialPrice p x n| ≤ radius R n) : HasSuprema R := by
  classical
  intro S live above
  obtain ⟨a, ha⟩ := live
  obtain ⟨b, hb⟩ := above
  let B := b - a + 1
  have scale : 1 ≤ B := le_add_of_nonneg_left (sub_nonneg.mpr (hb ha))
  have pos := zero_lt_one.trans_le scale
  obtain ⟨m, room⟩ := exists_nat_gt (B * K)
  have pm : 0 < (m : R) := lt_trans (by positivity) room
  choose! digit small step using next_digit (S := S) hK lower upper scale room.le
  let seq : ℕ → R := Nat.rec a fun n x => x + digit n x * p (atom n)
  have ok (n : ℕ) : Bracket S B n (seq n) := by
    induction n with
    | zero =>
      refine ⟨fun _ hu => hu ha, fun x hx => ?_⟩
      change x ≤ a + B * radius R 0
      rw [show radius R 0 = 1 by simp [radius]]
      unfold B
      linarith [hb hx]
    | succ n ih => exact step n (seq n) ih
  let d := fun n => digit n (seq n)
  have rep (n : ℕ) : seq n = a + ∑ i ∈ range n, (d i : R) * p (atom i) := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change seq n + (d n : R) * p (atom n) = _
      rw [sum_range_succ, ← add_assoc, ← ih]
  obtain ⟨z, hz⟩ := code_price tail d (m := m) (fun n => small n (seq n) (ok n))
  refine ⟨a + z, fun x hx => shrink (add_pos pos pm) (fun n => ?_),
    fun u hu => shrink pm (fun n => ?_)⟩
  · have hi : x ≤ seq n + B * radius R n := (ok n).2 hx
    linarith only [hi, rep n, (abs_le.mp (hz n)).1]
  · linarith only [(ok n).1 u hu, rep n, (abs_le.mp (hz n)).2]

/-- The unsigned dyadic market supplies all the bounds on subseries. -/
theorem complete_of_centered (c : Centered Set.univ (eval R) p K) : HasSuprema R := by
  have nn := BooleanFrontier.centered_nonneg c Set.univ_nonempty
  apply complete_of_series (by positivity : 0 < 2 * (K + 1)) _ (atom_upper c) _
  · intro i
    have eq : radius R i = 2 * radius R (i + 1) := by unfold radius; rw [pow_succ]; ring
    rw [eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (atom_lower c i) (by norm_num)
  intro x n
  obtain ⟨lo, hi⟩ := price_bounds c x n
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  exact sub_le_iff_le_add'.mpr hi

/-- A single static language distinguishes complete and incomplete fields. -/
theorem exists_iff_complete :
    (∃ P, IsLogicalInductorStream worlds (eval R) Set.univ P) ↔ HasSuprema R := by
  constructor
  · intro existsP
    obtain ⟨p, K, c⟩ := (static_exists_iff Set.univ (eval R)).mp existsP
    exact complete_of_centered c
  intro lub
  obtain ⟨p, c⟩ := (balanced (R := R) 0).fixed lub (by norm_num)
    (fun i _ => finiteUpside_of_initial bounded i)
  exact ⟨fun _ => p, li_of_centered (c 0 le_rfl)⟩

/-- Countability can be dropped from the finite-ticket criterion for
all individually bounded languages precisely over complete fields.
Already claim and world types in the lowest universe suffice to test it. -/
theorem balance_suffices_iff_complete :
    (∀ (Φ H : Type) (W : WorldStream H) (v : H → Φ → R),
      (∀ i, ∃ b, ∀ w ∈ W.atDay 0, |v w i| ≤ b) →
      (∃ m : ℕ, ∃ D : R, 1 ≤ D ∧ Balanced W v m D) →
      ∃ P, IsLogicalInductorStream W v Set.univ P) ↔ HasSuprema R := by
  constructor
  · intro h
    exact exists_iff_complete.mp (h _ _ worlds (eval R) bounded ⟨0, 2, by norm_num, balanced 0⟩)
  intro lub Φ H W v bound tests
  obtain ⟨p, fixed⟩ := (fixed_exists_iff lub).mpr
    ⟨fun n => finiteUpside_of_initial bound n, tests⟩
  exact ⟨_, fixed⟩

end Rati.LogicalInduction.Universal.Dyadic
