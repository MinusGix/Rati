/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPacking
import Rati.LogicalInduction.UniversalAffine

/-!
# Exactly how long a cancelling list must be

On static evidence the uniform quote over the winners' distinct profiles
pays every ticket at a gross factor at least the number of those profiles.
For the standard simplex with d claims, testing lists up to length k
therefore needs a factor of at most min k (d + 1). This is exact. Buy
each claim in a subset once and sell their basket, choosing a different
winner for each ticket. In particular, factor d can pass all tests
through length d and fail first at length d + 1.
-/

namespace Rati.LogicalInduction.Universal

open Finset

section Static

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {s : Set World} {eval : World → Φ → R} {m : ℕ} {D : R}

/-- On static evidence a common quote need only give weight to the
witness worlds in this list. The same profile can be reused for free. -/
theorem static_test_of_profiles (pos : 0 < D)
    (ts : List (Ticket (.const s) eval m)) (profiles : Finset (Φ → R))
    (valid : ↑profiles ⊆ eval '' s)
    (cover : ∀ t ∈ ts, eval t.winner ∈ profiles)
    (bound : (profiles.card : R) ≤ D) (cancel : (ts.map Ticket.shares).sum = 0) :
    (ts.map (Ticket.demand D)).sum ≤ 0 := by
  let p := BooleanFrontier.uniform profiles
  have center : Centered (↑profiles : Set (Φ → R)) id p (D - 1) := by
    have small := BooleanFrontier.uniform_centered (s := (↑profiles : Set (Φ → R)))
      (t := profiles) (eval := id) (by simp)
    exact fun q risk v hv => (small q risk v hv).trans (sub_le_sub bound le_rfl)
  have fit (t) (ht : t ∈ ts) : t.demand D ≤ value p t.shares := by
    apply (t.demand_le pos).mpr
    rw [centered_floor_iff, sub_add_cancel] at center
    refine center t.shares t.floor ?_ (eval t.winner) (cover t ht)
    intro v hv
    obtain ⟨w, hw, rfl⟩ := valid hv
    exact t.valid w hw
  have compare : (ts.map (Ticket.demand D)).sum ≤ (ts.map (fun t => value p t.shares)).sum :=
    List.sum_le_sum fit
  have eq (xs : List (Ticket (.const s) eval m)) :
      (xs.map (fun t => value p t.shares)).sum = value p (xs.map Ticket.shares).sum := by
    induction xs with
    | nil => simp
    | cons t xs ih => simp only [List.map_cons, List.sum_cons, value_add, ih]
  rwa [eq, cancel, value_zero] at compare

/-- A cancelling list passes if the gross factor covers either the
number of tickets or the number of worlds. -/
theorem static_test_of_length [Fintype World] (pos : 0 < D)
    (ts : List (Ticket (.const s) eval m))
    (bound : (min ts.length (Fintype.card World) : ℕ) ≤ (D : R))
    (cancel : (ts.map Ticket.shares).sum = 0) :
    (ts.map (Ticket.demand D)).sum ≤ 0 := by
  classical
  let T := (ts.map Ticket.winner).toFinset
  apply static_test_of_profiles pos ts (T.image eval) _ _ _ cancel
  · rw [coe_image]
    apply Set.image_mono
    intro w hw
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact t.possible
  · intro t ht
    exact mem_image_of_mem eval (List.mem_toFinset.mpr (List.mem_map_of_mem ht))
  · refine le_trans (Nat.cast_le.mpr (card_image_le.trans (le_min ?_ (card_le_univ T)))) bound
    simpa using (ts.map Ticket.winner).toFinset_card_le

end Static

namespace Simplex

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {d : ℕ}

def worlds (d : ℕ) : WorldStream (Option (Fin d)) := .const Set.univ

def payoff (w : Option (Fin d)) (i : Fin d) : R := if w = some i then 1 else 0

abbrev Bet (d m : ℕ) := Ticket (worlds d) (payoff R) m

/-- One unit of each claim in J. The basket pays either zero or one. -/
noncomputable def basket (J : Finset (Fin d)) : Portfolio (Fin d) R :=
  ∑ i ∈ J, Finsupp.single i 1

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem basket_none (J : Finset (Fin d)) :
    value (payoff R none) (basket R J) = 0 := by
  simp [basket, value_finset_sum, payoff]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem basket_some (J : Finset (Fin d)) (i : Fin d) :
    value (payoff R (some i)) (basket R J) = if i ∈ J then 1 else 0 := by
  simp [basket, value_finset_sum, payoff]

noncomputable def buy (m : ℕ) (i : Fin d) : Bet R d m :=
  ⟨m, le_rfl, Finsupp.single i 1, 0, fun w _ => by
    simp only [value_single, one_mul, payoff]
    split <;> simp, some i, trivial⟩

noncomputable def sell (m : ℕ) (J : Finset (Fin d)) : Bet R d m :=
  ⟨m, le_rfl, -(basket R J), -1, fun w _ => by
    rw [value_neg, neg_le_neg_iff]
    cases w with
    | none => rw [basket_none]; exact zero_le_one
    | some i => rw [basket_some]; split <;> simp, none, trivial⟩

/-- Each purchase has its own winner. The short basket wins at the origin. -/
noncomputable def certificate (m : ℕ) (J : Finset (Fin d)) : List (Bet R d m) :=
  sell R m J :: J.toList.map (buy R m)

theorem certificate_length (m : ℕ) (J : Finset (Fin d)) :
    (certificate R m J).length = J.card + 1 := by simp [certificate]

theorem certificate_cancel (m : ℕ) (J : Finset (Fin d)) :
    ((certificate R m J).map Ticket.shares).sum = 0 := by
  simp [certificate, List.map_map, sum_map_toList, Function.comp_def, buy, sell, basket]

theorem certificate_demand (m : ℕ) (J : Finset (Fin d)) (D : R) :
    ((certificate R m J).map (Ticket.demand D)).sum = ((J.card : R) + 1) / D - 1 := by
  have long (i : Fin d) : (buy R m i).demand D = 1 / D := by
    simp [buy, Ticket.demand, payoff]
  have short : (sell R m J).demand D = -1 + 1 / D := by
    simp [sell, Ticket.demand, basket_none]
  simp only [certificate, List.map_cons, List.sum_cons, short, List.map_map,
    sum_map_toList, Function.comp_apply, long, sum_const, nsmul_eq_mul]
  ring

variable {R} {D : R}

/-- Exact tradeoff between list length and gross factor. For the
lower bound take the largest basket that leaves room for its sale. -/
theorem tests_iff (d m k : ℕ) (pos : 0 < D) :
    (∀ ts : List (Bet R d m), ts.length ≤ k → (ts.map Ticket.shares).sum = 0 →
      (ts.map (Ticket.demand D)).sum ≤ 0) ↔ (min k (d + 1) : ℕ) ≤ (D : R) := by
  constructor
  · intro pass
    cases k with
    | zero => simpa using pos.le
    | succ k =>
      obtain ⟨J, _, card⟩ := exists_subset_card_eq
        (show min k d ≤ (univ : Finset (Fin d)).card by simp)
      have len : (certificate R m J).length ≤ k + 1 := by
        rw [certificate_length, card]
        exact Nat.succ_le_succ (min_le_left ..)
      have paid := pass _ len (certificate_cancel R m J)
      rw [certificate_demand, sub_nonpos, div_le_iff₀ pos, one_mul, card] at paid
      rw [show min (k + 1) (d + 1) = min k d + 1 by omega, Nat.cast_add, Nat.cast_one]
      exact paid
  intro lim ts len cancel
  apply static_test_of_length pos ts _ cancel
  rw [Fintype.card_option, Fintype.card_fin]
  exact (Nat.cast_le.mpr (min_le_min_right _ len)).trans lim

/-- With no length restriction, the exact gross factor is d + 1. -/
theorem balanced_iff (d m : ℕ) (pos : 0 < D) :
    Balanced (worlds d) (payoff R) m D ↔ (d : R) + 1 ≤ D := by
  constructor
  · intro pass
    have bound := (tests_iff d m (d + 1) pos).mp fun ts _ => pass ts
    simpa using bound
  intro large ts
  apply (tests_iff d m ts.length pos).mpr _ ts le_rfl
  exact (Nat.cast_le.mpr (min_le_right ..)).trans (by simpa using large)

/-- The dimension-plus-one test cannot be shortened, even for these
static Boolean-valued coordinates over an arbitrary ordered field. -/
theorem sharp (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (∀ ts : List (Bet R d m), ts.length ≤ d → (ts.map Ticket.shares).sum = 0 →
      (ts.map (Ticket.demand (d : R))).sum ≤ 0) ∧
    (∃ ts : List (Bet R d m), ts.length = d + 1 ∧ (ts.map Ticket.shares).sum = 0 ∧
      0 < (ts.map (Ticket.demand (d : R))).sum) ∧
    Balanced (worlds d) (payoff R) m ((d : R) + 1) := by
  have pos : (0 : R) < d := by exact_mod_cast hd
  refine ⟨(tests_iff d m d pos).mpr (Nat.cast_le.mpr (min_le_left ..)), ?_,
    (balanced_iff d m (by positivity : 0 < (d : R) + 1)).mpr le_rfl⟩
  refine ⟨certificate R m univ, ?_, certificate_cancel .., ?_⟩
  · simp [certificate_length]
  rw [certificate_demand, card_univ, Fintype.card_fin, sub_pos, lt_div_iff₀ pos, one_mul]
  exact lt_add_one _

end Simplex

end Rati.LogicalInduction.Universal
