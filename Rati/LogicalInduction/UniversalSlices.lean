/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalTwoDates

/-!
# Separating changes of evidence from the geometry of a single date

For existence, the only tests that have to mix dates are pairs of
opposing bets. Longer lists need only be tested on individual dates,
arbitrarily far out, at a common factor. A list can be moved to one
of these dates at the cost of the persistence factor. The proof works
even without maximizers, limits, a countability hypothesis or a price.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {A : R}

/-- The static test on one date, keeping the same type of tickets. -/
def OnDate (W : WorldStream World) (eval : World → Φ → R) (m n : ℕ) (A : R) : Prop :=
  ∀ ts : List (Ticket W eval m), (∀ t ∈ ts, t.day = n) →
    (ts.map Ticket.shares).sum = 0 → (ts.map (Ticket.demand A)).sum ≤ 0

/-- One common bound at arbitrarily late dates. No density or frequency
condition is imposed on the dates. -/
def GoodDates (W : WorldStream World) (eval : World → Φ → R) (m : ℕ) (A : R) : Prop :=
  ∀ k ≥ m, ∃ n ≥ k, OnDate W eval m n A

omit [IsStrictOrderedRing R] in
theorem Balanced.goodDates (bal : Balanced W eval m D) : GoodDates W eval m D :=
  fun k _ => ⟨k, le_rfl, fun ts _ => bal ts⟩

private theorem dated_pair_bound (keep : PersistsAt W eval m D) (pos : 0 < D)
    (t u : Ticket W eval m) (time : t.day ≤ u.day)
    (cancel : t.shares + u.shares = 0) : t.demand (D+1) + u.demand (D+1) ≤ 0 := by
  have opp : u.shares = -t.shares := eq_neg_of_add_eq_zero_right cancel
  have high (w) (hw : w ∈ W.atDay u.day) : value (eval w) t.shares ≤ -u.floor := by
    have h := u.valid w hw
    rw [opp, value_neg] at h
    linarith
  have lim := keep _ t.late _ time _ _ _ t.valid high _ t.possible
  have low := t.valid _ (W.anti time u.possible)
  rw [Ticket.demand, Ticket.demand, opp, value_neg]
  field_simp
  linarith

/-- Two-ticket tests and persistence differ by at most an additive unit
in their gross factors. The later bet can still win its own upside. -/
theorem PersistsAt.pairs (keep : PersistsAt W eval m D) (pos : 0 < D) :
    PairsAt W eval m (D+1) := by
  intro t u cancel
  rcases le_total t.day u.day with time | time
  · exact dated_pair_bound keep pos t u time cancel
  rw [add_comm]
  exact dated_pair_bound keep pos u t time (by rwa [add_comm])

/-- Move the witness to a later date, preserving the shares and floor.
A ceiling strictly below the required amount would violate persistence. -/
theorem PersistsAt.move (keep : PersistsAt W eval m D) (pos : 0 < D)
    (cost : 0 < A) (slack : 0 < ε) (t : Ticket W eval m) (late : t.day ≤ n) :
    ∃ u : Ticket W eval m, u.day = n ∧ u.shares = t.shares ∧ u.floor = t.floor ∧
      t.demand (D*A) ≤ u.demand A + ε := by
  let B := t.floor + (value (eval t.winner) t.shares - t.floor) / D - ε*A
  have win : ∃ v ∈ W.atDay n, B < value (eval v) t.shares := by
    by_contra! high
    have lim := keep _ t.late _ late _ _ _ t.valid high _ t.possible
    rw [mul_comm, ← div_le_iff₀ pos] at lim
    unfold B at lim
    linarith [mul_pos slack cost]
  obtain ⟨v, hv, more⟩ := win
  refine ⟨⟨n, t.late.trans late, t.shares, t.floor,
    fun w hw => t.valid _ (W.anti late hw), v, hv⟩, rfl, rfl, rfl, ?_⟩
  simp only [Ticket.demand]
  unfold B at more
  field_simp at more ⊢
  linarith

private theorem retime (keep : PersistsAt W eval m D) (pos : 0 < D)
    (cost : 0 < A) (slack : 0 < ε) (ts : List (Ticket W eval m))
    (late : ∀ t ∈ ts, t.day ≤ n) :
    ∃ us : List (Ticket W eval m), (∀ u ∈ us, u.day = n) ∧
      (us.map Ticket.shares).sum = (ts.map Ticket.shares).sum ∧
      (ts.map (Ticket.demand (D*A))).sum ≤
        (us.map (Ticket.demand A)).sum + ts.length * ε := by
  induction ts with
  | nil => exact ⟨[], by simp⟩
  | cons t ts ih =>
    obtain ⟨ht, rest⟩ := List.forall_mem_cons.mp late
    obtain ⟨u, hu, shares, _, pay⟩ := keep.move pos cost slack t ht
    obtain ⟨us, same, eq, sum⟩ := ih rest
    refine ⟨u :: us, List.forall_mem_cons.mpr ⟨hu, same⟩, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, shares, eq]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- No resolution or access to complete suprema is needed. The product
of the two constants is a valid gross factor, from the tested start. -/
theorem PersistsAt.balanced (keep : PersistsAt W eval m D)
    (dates : GoodDates W eval m A) (pos : 0 < D) (cost : 0 < A) :
    Balanced W eval m (D*A) := by
  classical
  intro ts cancel
  by_contra! gain
  let ε := (ts.map (Ticket.demand (D*A))).sum / (ts.length + 1 : R)
  have slack : 0 < ε := by unfold ε; positivity
  have pay : (ts.length + 1 : R) * ε = (ts.map (Ticket.demand (D*A))).sum :=
    mul_div_cancel₀ _ (by positivity)
  obtain ⟨n, late, test⟩ := dates _ (le_max_left m (ts.toFinset.sup Ticket.day))
  have later (t) (ht : t ∈ ts) : t.day ≤ n :=
    (Finset.le_sup (f := Ticket.day) (List.mem_toFinset.mpr ht)).trans
      ((le_max_right ..).trans late)
  obtain ⟨us, same, eq, lim⟩ := retime keep pos cost slack ts later
  linarith [test us same (eq.trans cancel)]

/-- Mixed-date tests of length two and occasional single-date tests
of arbitrary length characterize existence of a uniform test factor. -/
theorem balanced_iff_dates (live : ∀ n ≥ m, (W.atDay n).Nonempty) :
    (∃ D : R, 1 ≤ D ∧ Balanced W eval m D) ↔
      ∃ D A : R, 1 ≤ D ∧ 1 ≤ A ∧ PairsAt W eval m D ∧ GoodDates W eval m A := by
  refine ⟨fun ⟨D, one, bal⟩ => ⟨D, D, one, one, bal.pairs, bal.goodDates⟩, ?_⟩
  rintro ⟨D, A, d, a, pairs, dates⟩
  have pos := zero_lt_one.trans_le d
  exact ⟨D*A, one_le_mul_of_one_le_of_one_le d a,
    (pairs.persistsAt pos live).balanced dates pos (zero_lt_one.trans_le a)⟩

/-- Only the final realization of prices uses the size of the language
or the existence of suprema. -/
theorem exists_iff_dates [Archimedean R] (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ n, (W.atDay n).Nonempty) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
      ∃ m : ℕ, ∃ D A : R, 1 ≤ D ∧ 1 ≤ A ∧ PairsAt W eval m D ∧ GoodDates W eval m A := by
  constructor
  · rintro ⟨P, safe⟩
    obtain ⟨m, D, one, bal⟩ := packing_of_li safe
    exact ⟨(unrestricted_iff.mp safe).1, m, D, D, one, one, bal.pairs, bal.goodDates⟩
  rintro ⟨cap, m, tests⟩
  obtain ⟨_, one, bal⟩ := (balanced_iff_dates (fun i _ => live i)).mpr tests
  exact exists_of_balance access cap one bal

end Rati.LogicalInduction.Universal
