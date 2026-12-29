/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalExistence
import Rati.LogicalInduction.UniversalFixed

/-!
# A single dyadic language with consistent finite prices

Worlds are finite subsets of the natural numbers. A claim is an infinite
bitstream. Its payoff adds the weights 2⁻⁽ⁱ⁺¹⁾ at exactly those positions
where the bit is true and the world contains i.

Every finite list of tickets admits a common price at depth one. Enlarge
each winner to a shared finite set U and use half the payoff in U. For
every countable sublanguage the approximation theorem then gives a
constant protected price of depth 1 + δ for arbitrarily small δ > 0.

A center for the full language must simultaneously price every binary
subseries of its singleton prices. We derive the required finite bounds.
-/

namespace Rati.LogicalInduction.Universal.Dyadic

open Finset

abbrev World := Finset ℕ
abbrev Claim := ℕ → Bool

def worlds : WorldStream World := .const Set.univ

variable (R : Type*) [Field R]

def radius (n : ℕ) : R := (1 / 2 : R) ^ n

def eval (F : World) (x : Claim) : R :=
  ∑ i ∈ F, if x i then radius R (i + 1) else 0

variable {R} [LinearOrder R] [IsStrictOrderedRing R]

theorem radius_pos (n : ℕ) : 0 < radius R n := by unfold radius; positivity

private theorem tail (F : World) (n : ℕ) (late : ∀ i ∈ F, n ≤ i) :
    ∑ i ∈ F, radius R (i + 1) ≤ radius R n := by
  induction F using Finset.induction_on_min generalizing n with
  | empty => simpa using (radius_pos (R := R) n).le
  | insert i F hi ih =>
    rw [sum_insert (show i ∉ F from fun h => (hi i h).false)]
    calc
      _ ≤ radius R (i + 1) + radius R (i + 1) :=
        add_le_add_right (ih (i + 1) hi) _
      _ = radius R i := by unfold radius; rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (late i (mem_insert_self ..))

private theorem eval_tail (x : Claim) (F : World) (n : ℕ) (late : ∀ i ∈ F, n ≤ i) :
    0 ≤ eval R F x ∧ eval R F x ≤ radius R n := by
  constructor
  · exact sum_nonneg fun i _ => by split; exacts [(radius_pos _).le, le_rfl]
  · refine le_trans (sum_le_sum fun i _ => ?_) (tail F n late)
    split; exacts [le_rfl, (radius_pos _).le]

theorem unit (F : World) (x : Claim) : 0 ≤ eval R F x ∧ eval R F x ≤ 1 := by
  simpa [radius] using eval_tail (R := R) x F 0 (fun i _ => Nat.zero_le i)

theorem bounded (x : Claim) : ∃ b : R, ∀ F ∈ worlds.atDay 0, |eval R F x| ≤ b := by
  refine ⟨1, fun F _ => ?_⟩
  obtain ⟨lo, hi⟩ := unit (R := R) F x
  rwa [abs_of_nonneg lo]

variable {Φ : Type*}

/-- Reflection in a finite union of winners covers all the required prices
in a finite test. The language need not be countable or injectively named. -/
theorem finite_quotes (f : Φ → Claim) (m : ℕ)
    (ts : List (Ticket worlds (fun w i => eval R w (f i)) m)) :
    ∃ p : Φ → R, ∀ t ∈ ts, t.demand 2 ≤ value p t.shares := by
  classical
  let U := (ts.map Ticket.winner).toFinset.sup id
  let v := fun F i => eval R F (f i)
  refine ⟨(1 / 2 : R) • v U, fun t ht => ?_⟩
  have sub : t.winner ⊆ U :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem ht))
  have add : v U = v (U \ t.winner) + v t.winner := by
    funext i
    exact (sum_sdiff sub).symm
  have low : t.floor ≤ value (v (U \ t.winner)) t.shares :=
    t.valid (U \ t.winner) trivial
  rw [value_smul_left, add, value_add_left, Ticket.demand]
  change t.floor + (value (v t.winner) t.shares - t.floor) / 2 ≤ _
  linarith

theorem balanced_sub (f : Φ → Claim) (m : ℕ) :
    Balanced worlds (fun w i => eval R w (f i)) m 2 :=
  balanced_of_finite_quotes (finite_quotes f m)

theorem balanced (m : ℕ) : Balanced worlds (eval R) m 2 := balanced_sub id m

theorem countable_center [Archimedean R] [Countable Φ] (f : Φ → Claim) {δ : R}
    (slack : 0 < δ) :
    ∃ p, Centered Set.univ (fun w i => eval R w (f i)) p (1 + δ) := by
  have cap : ∀ n ≥ 0, FiniteUpside (worlds.atDay n) (fun w i => eval R w (f i)) Set.univ :=
    fun _ _ => finiteUpside_of_bounded (fun i => bounded (f i))
  obtain ⟨P, center, _⟩ := (balanced_sub f 0).approximate (by norm_num) cap slack zero_lt_one
  exact ⟨P 0, by
    simpa [worlds, WorldStream.const, show (2 : R) - 1 = 1 by norm_num] using center 0 le_rfl⟩

theorem countable_safe [Archimedean R] [Countable Φ] (f : Φ → Claim) :
    ∃ p, IsLogicalInductorStream worlds (fun w i => eval R w (f i)) Set.univ (fun _ => p) := by
  obtain ⟨p, c⟩ := countable_center f (zero_lt_one : (0 : R) < 1)
  exact ⟨p, li_of_centered c⟩

/-- A singleton bit and the prices of the first n selected bits. -/
def atom (i : ℕ) : Claim := fun j => decide (i = j)

def partialPrice (p : Claim → R) (x : Claim) (n : ℕ) :=
  ∑ i ∈ range n, if x i then p (atom i) else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem eval_atom (F : World) (i : ℕ) :
    eval R F (atom i) = if i ∈ F then radius R (i + 1) else 0 := by
  simp [eval, atom]

variable {p : Claim → R} {K : R}

theorem atom_lower (c : Centered Set.univ (eval R) p K) (i : ℕ) :
    radius R (i + 1) ≤ (K + 1) * p (atom i) := by
  have eq := centered_floor_iff.mp c (Finsupp.single (atom i) 1) 0
    (fun F _ => by simpa using (unit (R := R) F (atom i)).1) {i} trivial
  simpa [eval_atom] using eq

theorem atom_upper (c : Centered Set.univ (eval R) p K) (i : ℕ) :
    p (atom i) ≤ radius R (i + 1) := by
  have hK := BooleanFrontier.centered_nonneg c Set.univ_nonempty
  have low (F : World) (_ : F ∈ Set.univ) :
      -radius R (i + 1) ≤ value (eval R F) (-Finsupp.single (atom i) 1) := by
    simp only [value_neg, value_single, one_mul, neg_le_neg_iff, eval_atom]
    split; exacts [le_rfl, (radius_pos _).le]
  have eq := centered_floor_iff.mp c _ _ low ∅ trivial
  have h := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (low ∅ trivial)).trans eq)
    (by positivity : 0 < K + 1)
  simpa using h

/-- The remainder after subtracting the first n selected singleton claims. -/
noncomputable def remainder (R : Type*) [Field R] (x : Claim) (n : ℕ) : Portfolio Claim R := by
  classical
  exact Finsupp.single x 1 -
    ∑ i ∈ range n, if x i then Finsupp.single (atom i) 1 else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem value_remainder (u : Claim → R) (x : Claim) (n : ℕ) :
    value u (remainder R x n) = u x - partialPrice u x n := by
  simp only [remainder, sub_eq_add_neg, value_add, value_neg, value_single, one_mul,
    value_finset_sum, partialPrice]
  congr 2
  exact sum_congr rfl fun i _ => by split <;> simp

theorem eval_remainder (x : Claim) (n : ℕ) (F : World) :
    0 ≤ value (eval R F) (remainder R x n) ∧ value (eval R F) (remainder R x n) ≤ radius R n := by
  have range_eq (F : World) :
      partialPrice (eval R F) x n = eval R (F.filter (· < n)) x := by
    have set_eq : F.filter (· < n) = (range n).filter (· ∈ F) := by ext; simp [and_comm]
    rw [set_eq, eval, sum_filter]
    exact sum_congr rfl fun i _ => by
      rw [eval_atom]
      by_cases h : i ∈ F <;> simp [h]
  rw [value_remainder, range_eq]
  have late (i) (hi : i ∈ F \ F.filter (· < n)) : n ≤ i := by
    obtain ⟨mem, cut⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun lt => cut (mem_filter.mpr ⟨mem, lt⟩)
  simpa only [eval, sum_sdiff_eq_sub (filter_subset ..)] using eval_tail x _ n late (R := R)

theorem price_bounds (c : Centered Set.univ (eval R) p K) (x : Claim) (n : ℕ) :
    partialPrice p x n ≤ p x ∧ p x ≤ partialPrice p x n + radius R n := by
  let q := remainder R x n
  have bounds := eval_remainder (R := R) x n
  have hK := BooleanFrontier.centered_nonneg c Set.univ_nonempty
  have pos : 0 < K + 1 := by positivity
  have lo := centered_floor_iff.mp c q 0 (fun w _ => (bounds w).1) ∅ trivial
  have hi := centered_floor_iff.mp c (-q) (-radius R n)
    (fun w _ => by rw [value_neg]; exact neg_le_neg (bounds w).2) ∅ trivial
  rw [value_neg, value_neg] at hi
  have left := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (bounds ∅).1).trans lo) pos
  have right := nonneg_of_mul_nonneg_right
    ((sub_nonneg.mpr (neg_le_neg (bounds ∅).2)).trans hi) pos
  simp only [q, value_remainder] at left right
  constructor <;> linarith only [left, right]

end Rati.LogicalInduction.Universal.Dyadic
