/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCardinalityField
import Rati.LogicalInduction.UniversalCoordinates
import Rati.LogicalInduction.BooleanFrontierSyntax

/-!
# A symmetric market where one bit never resolves

Worlds are finite sets of indices with a common sign. At date n they
must include the first n indices. Each claim is a bitstream, paying the
signed sum of its selected dyadic weights in the world. Both signs stay
possible on every date, and reflection makes zero prices safe.

Every singleton payoff eventually equals a fixed multiple of the first.
A small variation budget therefore bounds the error in these ratios for
all singleton prices simultaneously, even before the ratios are forced.
-/

namespace Rati.LogicalInduction.Universal.Signed

open Rati.LogicalInduction.Universal.Dyadic Finset

abbrev Scenario := Dyadic.World × Bool

def stream : WorldStream Scenario where
  atDay n := {w | range n ⊆ w.1}
  anti _ _ le _ mem := (range_mono le).trans mem

theorem live (n : ℕ) : (stream.atDay n).Nonempty := ⟨(range n, true), Subset.rfl⟩

def payoff (R : Type*) [Field R] (w : Scenario) : Claim → R :=
  (if w.2 then (1 : R) else -1) • Dyadic.eval R w.1

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p : Claim → R} {P : Market Claim R} {K V d : R} {i n : ℕ}

theorem unit (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (w : Scenario) (x : Claim) : |payoff R w x| ≤ 1 := by
  obtain ⟨lo, hi⟩ := Dyadic.unit (R := R) w.1 x
  rw [payoff, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg lo]
  split <;> simpa using hi

theorem zero_center (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    Centered (stream.atDay n) (payoff R) 0 1 := by
  apply BooleanFrontier.centered_of_reflections
  rintro ⟨F, b⟩ hw _
  refine ⟨(F, !b), hw, fun x _ => ?_⟩
  cases b <;> simp [payoff]

theorem zero_safe (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsLogicalInductorStream stream (payoff R) Set.univ 0 :=
  li_of_eventually_centered (N := 0) (fun x => ⟨1, fun w _ => unit R w x⟩)
    (fun n _ => zero_center R n)

private theorem abs_value (w : Scenario) (q : Portfolio Claim R) :
    |value (payoff R w) q| = |value (Dyadic.eval R w.1) q| := by
  rw [payoff, value_smul_left, abs_mul]
  split <;> simp

private theorem spread_pair {q : Portfolio Claim R} {s : Set Scenario}
    (bound : ∀ F, |value (Dyadic.eval R F) q| ≤ d) :
    Spread s (payoff R) q (2 * d) := by
  intro v _ w _
  have test (u : Scenario) : |value (payoff R u) q| ≤ d := (abs_value u q).trans_le (bound u.1)
  linarith [(abs_le.mp (test v)).2, (abs_le.mp (test w)).1]

private theorem singleton_bound (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (k : ℕ) (F : Dyadic.World) :
    |value (Dyadic.eval R F) (Finsupp.single (atom k) 1)| ≤ radius R (k + 1) := by
  rw [value_single, one_mul, eval_atom]
  split
  · exact (abs_of_pos (radius_pos _)).le
  · simpa using (radius_pos (R := R) (k + 1)).le

/-- The first singleton can always pay either +1/2 or −1/2, even if
extra worlds remain possible alongside the two signed prefixes. -/
theorem unresolved_of_prefixes (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : WorldStream Scenario} (mem : ∀ n b, (range (n + 1), b) ∈ W.atDay n) :
    ¬ Resolves W (payoff R) := by
  intro resolve
  have width : Spread (W.atDay 0) (payoff R) (Finsupp.single (atom 0) 1) 1 := by
    convert spread_pair (s := W.atDay 0) (singleton_bound R 0) using 1
    norm_num [radius]
  obtain ⟨n, _, small⟩ := resolve _ _ width (1 / 2) (by norm_num)
  have bad := small _ (mem n true) _ (mem n false)
  norm_num [payoff, eval_atom, radius] at bad

theorem not_resolves (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ Resolves stream (payoff R) :=
  unresolved_of_prefixes R fun _ _ => range_mono (Nat.le_succ _)

private theorem quote_bound (center : Centered (stream.atDay i) (payoff R) p K)
    {q : Portfolio Claim R} (bound : ∀ F, range i ⊆ F → |value (Dyadic.eval R F) q| ≤ d) :
    |value p q| ≤ d := by
  have all (w) (hw : w ∈ stream.atDay i) : |value (payoff R w) q| ≤ d :=
    (abs_value w q).trans_le (bound w.1 hw)
  have nn := BooleanFrontier.centered_nonneg center (live i)
  have floors := center.respects nn (Within.refl _ _ p (by positivity))
  have lo := floors q (-d) (fun w hw => (abs_le.mp (all w hw)).1) (live i)
  have hi := floors (-q) (-d) (fun w hw => by
    rw [value_neg, neg_le_neg_iff]
    exact (abs_le.mp (all w hw)).2) (live i)
  rw [value_neg, neg_le_neg_iff] at hi
  exact abs_le.mpr ⟨lo, hi⟩

theorem singleton (center : Centered (stream.atDay i) (payoff R) p K) (k : ℕ) :
    |p (atom k)| ≤ radius R (k + 1) := by
  simpa using quote_bound center (fun F _ => singleton_bound R k F)

theorem truncation (center : Centered (stream.atDay i) (payoff R) p K) (x : Claim) (n : ℕ) :
    |value p (remainder R x n)| ≤ radius R n := by
  apply quote_bound center
  intro F _
  obtain ⟨lo, hi⟩ := eval_remainder (R := R) x n F
  rwa [abs_of_nonneg lo]

private noncomputable def hedge (R : Type*) [Field R] (k : ℕ) : Portfolio Claim R :=
  Finsupp.single (atom k) 1 - Finsupp.single (atom 0) (radius R k)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem hedge_value (p : Claim → R) (k : ℕ) :
    value p (hedge R k) = p (atom k) - radius R k * p (atom 0) := by
  simp [hedge, sub_eq_add_neg, value_add]

theorem twice (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (k : ℕ) :
    2 * radius R (k + 1) = radius R k := by
  unfold radius
  rw [pow_succ]
  ring

private theorem hedge_width (k : ℕ) :
    Spread (stream.atDay i) (payoff R) (hedge R k) (radius R k) := by
  rw [← twice R k]
  refine spread_pair (fun F => ?_)
  rw [hedge_value, eval_atom, eval_atom]
  have eq : radius R k * radius R 1 = radius R (k + 1) := by simp [radius, pow_succ]
  have pos := radius_pos (R := R) (k + 1)
  split_ifs <;> simp [eq, abs_of_pos pos, pos.le]

private theorem hedge_zero (center : Centered (stream.atDay n) (payoff R) p K)
    (k : ℕ) (late : k < n) : value p (hedge R k) = 0 := by
  apply abs_nonpos_iff.mp
  apply quote_bound center
  intro F sub
  rw [hedge_value, eval_atom, eval_atom, ite_eq_left (sub (mem_range.mpr late)),
    ite_eq_left (sub (mem_range.mpr (show 0 < n by omega)))]
  simp [radius, pow_succ]

/-- A later quote prices the hedge exactly. Its current price is paid
for by the remaining variation in the hedge's own units. -/
theorem singleton_ratio (var : VariationAt stream (payoff R) P i V)
    (deep : ∀ n ≥ i, Centered (stream.atDay n) (payoff R) (P n) K) (k : ℕ) :
    |P i (atom k) - radius R k * P i (atom 0)| ≤ radius R k * V := by
  have later := le_max_left i (k + 1)
  have dist := var.distance later (live _) (radius_pos k) (hedge_width k)
  rw [hedge_zero (deep _ later) k (le_max_right i (k + 1)), zero_sub, abs_neg, hedge_value] at dist
  exact dist

end Rati.LogicalInduction.Universal.Signed
