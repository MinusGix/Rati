/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDictionary
import Rati.LogicalInduction.UniversalSlices
import Rati.LogicalInduction.UniversalSupport
import Rati.LogicalInduction.UniversalSimplex

/-!
# A sharp dimension bound on a single date

If `d` books span the bounded portfolios modulo cash, every cancelling
list on this date passes at factor `d + 1`, provided portfolios with a
floor have finite upside. Converting the list to book holdings need
not preserve literal cancellation. The total book holding then pays a
constant, so a single additional ticket cancels it at exactly that value.
No common quote or completeness hypothesis is required.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {s : Set World} {eval : World → Φ → R}
  {books : ι → Portfolio Φ R} {m n : ℕ} {D b : R}

/-- After compression at most one more winner than there are claims
needs to be covered. The set of possible worlds can be infinite. -/
theorem static_balanced_of_card [Fintype Φ] (s : Set World) (eval : World → Φ → R) (m : ℕ) :
    Balanced (.const s) eval m (Fintype.card Φ + 1 : R) := by
  classical
  apply balanced_iff_short.mpr
  intro ts size cancel
  let T := (ts.map Ticket.winner).toFinset
  apply static_test_of_profiles (by positivity) ts (T.image eval) _ _ _ cancel
  · rw [coe_image]
    apply Set.image_mono
    intro w hw
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact t.possible
  · intro t ht
    exact mem_image_of_mem eval (List.mem_toFinset.mpr (List.mem_map_of_mem ht))
  · have small : (T.image eval).card ≤ ts.length :=
      card_image_le.trans (by simpa using (ts.map Ticket.winner).toFinset_card_le)
    exact_mod_cast small.trans size

/-- On a static market the test also bounds the total demand on any
list whose net holdings have a constant payoff. -/
theorem Balanced.static_bound (bal : Balanced (.const s) eval m D) (live : s.Nonempty)
    (ts : List (Ticket (.const s) eval m))
    (fixed : ∀ w ∈ s, value (eval w) (ts.map Ticket.shares).sum = b) :
    (ts.map (Ticket.demand D)).sum ≤ b := by
  obtain ⟨w, hw⟩ := live
  let close : Ticket (.const s) eval m :=
    ⟨m, le_rfl, -(ts.map Ticket.shares).sum, -b,
      fun v hv => by rw [value_neg, fixed v hv], w, hw⟩
  have exactPrice : close.demand D = -b := by
    simp [Ticket.demand, close, value_neg, fixed w hw]
  have paid := bal (close :: ts) (by simp [close])
  rw [List.map_cons, List.sum_cons, exactPrice] at paid
  linarith

open Dictionary

/-- Transfer each ticket's floor to the representing book portfolio.
The omitted cash is the same on both sides of the accounting identity. -/
private theorem Spans.encode_list (span : Spans (W.atDay n) eval books)
    (cap : FiniteUpside (W.atDay n) eval Set.univ) (D : R) (ts : List (Ticket W eval m))
    (same : ∀ t ∈ ts, t.day = n) :
    ∃ (us : List (Ticket (.const (W.atDay n)) (payoff eval books) m)) (a : R),
      (∀ w ∈ W.atDay n, value (eval w) (ts.map Ticket.shares).sum =
        a + value (payoff eval books w) (us.map Ticket.shares).sum) ∧
      (ts.map (Ticket.demand D)).sum = a + (us.map (Ticket.demand D)).sum := by
  induction ts with
  | nil => exact ⟨[], 0, by simp⟩
  | cons t ts ih =>
    obtain ⟨day, rest⟩ := List.forall_mem_cons.mp same
    have low : ∀ w ∈ W.atDay n, t.floor ≤ value (eval w) t.shares := day ▸ t.valid
    have win : t.winner ∈ W.atDay n := day ▸ t.possible
    obtain ⟨B, high⟩ := cap _ trivial _ low
    have width : Spread (W.atDay n) eval t.shares |B - t.floor| :=
      fun w hw v hv => (sub_le_sub (high w hw) (low v hv)).trans (le_abs_self _)
    obtain ⟨q, c, fit⟩ := span _ _ (abs_nonneg _) width
    change ∀ w ∈ W.atDay n, value (eval w) t.shares = c + value (payoff eval books w) q at fit
    let u : Ticket (.const (W.atDay n)) (payoff eval books) m :=
      ⟨m, le_rfl, q, t.floor - c, fun w hw =>
        sub_le_iff_le_add'.mpr ((low w hw).trans_eq (fit w hw)), t.winner, win⟩
    have demand : t.demand D = c + u.demand D := by
      simp only [Ticket.demand, fit _ win, u]
      ring
    obtain ⟨us, a, holds, cost⟩ := ih rest
    refine ⟨u :: us, c + a, fun w hw => ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, value_add, fit w hw, holds w hw]
      exact add_add_add_comm ..
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, demand, cost,
      add_add_add_comm]

/-- Any static balance certificate on the books lifts to a single-date
test in the entire language at the same factor. -/
theorem Spans.onDate_of_balanced (span : Spans (W.atDay n) eval books)
    (cap : FiniteUpside (W.atDay n) eval Set.univ)
    (bal : Balanced (.const (W.atDay n)) (payoff eval books) m D) :
    OnDate W eval m n D := by
  intro ts same cancel
  obtain ⟨us, a, holds, cost⟩ := span.encode_list cap D ts same
  have fixed (w) (hw : w ∈ W.atDay n) :
      value (payoff eval books w) (us.map Ticket.shares).sum = -a := by
    have eq := holds w hw
    rw [cancel, value_zero] at eq
    exact eq_neg_of_add_eq_zero_right eq.symm
  by_cases live : (W.atDay n).Nonempty
  · linarith [bal.static_bound live us fixed]
  cases ts with
  | nil => simp
  | cons t ts => exact (live ⟨t.winner, (same t (by simp)) ▸ t.possible⟩).elim

/-- Only the number of spanning books matters, with no size bound on
the claim type. The books may be dependent or individually unbounded. -/
theorem Spans.onDate [Fintype ι] (span : Spans (W.atDay n) eval books)
    (cap : FiniteUpside (W.atDay n) eval Set.univ) (m : ℕ) :
    OnDate W eval m n (Fintype.card ι + 1 : R) :=
  span.onDate_of_balanced cap (static_balanced_of_card _ _ m)

end Rati.LogicalInduction.Universal
