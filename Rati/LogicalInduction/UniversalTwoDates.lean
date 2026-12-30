/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalSettling
import Rati.LogicalInduction.UniversalExistence
import Rati.LogicalInduction.UniversalFixed

/-!
# Two dates suffice on resolving evidence

At gross factor `D`, any payoff above an earlier floor must remain
possible up to a factor of `D`, as tested by every later ceiling.
Once each bounded portfolio resolves, this comparison implies the
entire family of cancelling ticket inequalities at the very same
factor. No limiting world or limiting price in the field is needed.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {D : R}

/-- Even if no world survives forever, persistence prevents a live
tail from ending. The empty future would certify a negative ceiling on cash. -/
theorem PersistsAt.live (keep : PersistsAt W eval m D) (pos : 0 < D)
    (hi : m ≤ i) (here : (W.atDay i).Nonempty) (hn : i ≤ n) :
    (W.atDay n).Nonempty := by
  by_contra none
  obtain ⟨w, hw⟩ := here
  have bad := keep i hi n hn 0 0 (-1) (by simp)
    (fun v hv => (none ⟨v, hv⟩).elim) w hw
  simp only [value_zero, sub_zero, mul_neg, mul_one] at bad
  linarith

/-- Only opposite bets are compared. Their dates need not coincide. -/
def PairsAt (W : WorldStream World) (eval : World → Φ → R) (m : ℕ) (D : R) : Prop :=
  ∀ t u : Ticket W eval m, t.shares + u.shares = 0 → t.demand D + u.demand D ≤ 0

omit [IsStrictOrderedRing R] in
theorem Balanced.pairs (bal : Balanced W eval m D) : PairsAt W eval m D := by
  intro t u cancel
  simpa using bal [t, u] (by simpa)

/-- A purchase and a later sale with opposite shares suffice for
necessity. The later winner contributes at least the certified floor. -/
theorem PairsAt.persistsAt (bal : PairsAt W eval m D) (pos : 0 < D)
    (live : ∀ n ≥ m, (W.atDay n).Nonempty) : PersistsAt W eval m D := by
  intro i hi n hn q b B low high w hw
  obtain ⟨v, hv⟩ := live n (hi.trans hn)
  let buy : Ticket W eval m := ⟨i, hi, q, b, low, w, hw⟩
  let sell : Ticket W eval m := ⟨n, hi.trans hn, -q, -B, fun u hu => by
    rw [value_neg]; exact neg_le_neg (high u hu), v, hv⟩
  have paid := bal buy sell (by simp [buy, sell])
  simp only [buy, sell, Ticket.demand, value_neg] at paid
  have nn := div_nonneg (sub_nonneg.mpr (neg_le_neg (high v hv))) pos.le
  rw [mul_comm, ← div_le_iff₀ pos]
  linarith

theorem Balanced.persistsAt (bal : Balanced W eval m D) (pos : 0 < D)
    (live : ∀ n ≥ m, (W.atDay n).Nonempty) : PersistsAt W eval m D :=
  bal.pairs.persistsAt pos live

/-- A portfolio with a floor has a small range eventually. No day has
to attain either extreme. -/
theorem Resolves.above (settle : Resolves W eval) (cap : FiniteUpside (W.atDay i) eval Set.univ)
    {b : R} (low : ∀ w ∈ W.atDay i, b ≤ value (eval w) q) (pos : 0 < ε) :
    ∃ n ≥ i, Spread (W.atDay n) eval q ε := by
  obtain ⟨a, high⟩ := cap q trivial b low
  exact settle.range (d := |a - b|) (fun w hw v hv =>
    (sub_le_sub (high w hw) (low v hv)).trans (le_abs_self _)) (abs_nonneg _) pos

/-- Approximate every ticket by the realized price at *any* later
world once the payoff range there is small. -/
theorem PersistsAt.near (keep : PersistsAt W eval m D) (pos : 0 < D)
    (t : Ticket W eval m) (hn : t.day ≤ n) (small : Spread (W.atDay n) eval t.shares ε)
    (w : World) (hw : w ∈ W.atDay n) :
    t.demand D ≤ value (eval w) t.shares + ε := by
  have high (v) (hv : v ∈ W.atDay n) : value (eval v) t.shares ≤ value (eval w) t.shares + ε :=
    sub_le_iff_le_add'.mp (small v hv w hw)
  have pay := keep _ t.late _ hn _ _ _ t.valid high _ t.possible
  rw [Ticket.demand, ← le_sub_iff_add_le', div_le_iff₀ pos, mul_comm]
  exact pay

private theorem demand_bound (settle : Resolves W eval)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (keep : PersistsAt W eval m D) (pos : 0 < D) (slack : 0 < ε)
    (ts : List (Ticket W eval m)) :
    ∃ n ≥ m, ∀ j ≥ n, ∀ w ∈ W.atDay j,
      (ts.map (Ticket.demand D)).sum ≤
        value (eval w) (ts.map Ticket.shares).sum + ts.length * ε := by
  induction ts with
  | nil => exact ⟨m, le_rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨i, hi, small⟩ := settle.above (cap _ t.late) t.valid slack
    obtain ⟨n, hn, later⟩ := ih
    refine ⟨max i n, hn.trans (le_max_right ..), fun j hj w hw => ?_⟩
    have ij := (le_max_left ..).trans hj
    have next := keep.near pos t (hi.trans ij) (small.mono (W.anti ij)) w hw
    simp only [List.map_cons, List.sum_cons, List.length_cons, value_add,
      Nat.cast_add, Nat.cast_one]
    linarith [later j ((le_max_right ..).trans hj) w hw]

/-- From two dates to arbitrarily many dates, without increasing the factor. -/
theorem Resolves.balanced (settle : Resolves W eval)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (keep : PersistsAt W eval m D) (pos : 0 < D) : Balanced W eval m D := by
  intro ts cancel
  by_contra! gain
  have here : (W.atDay m).Nonempty := by
    cases ts with
    | nil => simp at gain
    | cons t ts => exact ⟨_, W.anti t.late t.possible⟩
  let ε := (ts.map (Ticket.demand D)).sum / (ts.length + 1 : R)
  have he : 0 < ε := by unfold ε; positivity
  have pay : (ts.length + 1 : R) * ε = (ts.map (Ticket.demand D)).sum :=
    mul_div_cancel₀ _ (by positivity)
  obtain ⟨n, hn, lim⟩ := demand_bound settle cap keep pos he ts
  obtain ⟨w, hw⟩ := keep.live pos le_rfl here hn
  have bad := lim n le_rfl w hw
  rw [cancel, value_zero, zero_add] at bad
  linarith

theorem Resolves.balanced_iff (settle : Resolves W eval)
    (live : ∀ n ≥ m, (W.atDay n).Nonempty)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ) (pos : 0 < D) :
    Balanced W eval m D ↔ PersistsAt W eval m D :=
  ⟨fun h => h.persistsAt pos live, fun h => settle.balanced cap h pos⟩

/-- With suprema, the exact factor works from the tested date, with
a constant price even if no world survives. -/
theorem Balanced.fixed_wealth (bal : Balanced W eval m D) (lub : HasSuprema R)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ) (one : 1 ≤ D) :
    ∃ p, WealthAt W eval (fun _ => p) m (D-1) := by
  obtain ⟨p, deep⟩ := bal.fixed lub (zero_lt_one.trans_le one) cap
  have still : VariationAt W eval (fun _ => p) m 0 := by
    intro n _ _ H _
    simp [tick]
  refine ⟨p, ?_⟩
  simpa using wealth_of_variation still deep (sub_nonneg.mpr one) (B := 0) le_rfl (by simp)

theorem Resolves.fixed_wealth_iff (settle : Resolves W eval) (lub : HasSuprema R)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (live : ∀ n ≥ m, (W.atDay n).Nonempty) (one : 1 ≤ D) :
    (∃ p, WealthAt W eval (fun _ => p) m (D-1)) ↔ PersistsAt W eval m D := by
  have pos := zero_lt_one.trans_le one
  refine ⟨?_, fun keep => (settle.balanced cap keep pos).fixed_wealth lub cap one⟩
  rintro ⟨p, bound⟩
  exact (balanced_of_common (p := p) pos (fun _ hi =>
    one_day_of_wealth bound hi)).persistsAt pos live

variable [Archimedean R]

/-- Two ways to realize a coherent set of cuts. -/
theorem exists_of_balance (access : Countable Φ ∨ HasSuprema R)
    (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (one : 1 ≤ D) (bal : Balanced W eval m D) :
    ∃ P, IsLogicalInductorStream W eval Set.univ P := by
  rcases access with count | lub
  · exact exists_unrestricted_iff.mpr ⟨cap, m, D, one, bal⟩
  obtain ⟨_, bound⟩ := bal.fixed_wealth lub (fun i _ => cap i) one
  exact ⟨_, bound.protects cap⟩

/-- On resolving evidence, a comparison of two dates is the entire
cross-date obstruction to unrestricted safety. The claim collection
can be arbitrary if the field admits suprema. -/
theorem Resolves.exists_iff (settle : Resolves W eval) (access : Countable Φ ∨ HasSuprema R) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Persists W eval := by
  refine ⟨fun ⟨_, safe⟩ => ⟨(unrestricted_iff.mp safe).1, persists_of_safe safe⟩, ?_⟩
  rintro ⟨cap, m, D, one, keep⟩
  exact exists_of_balance access cap one
    (settle.balanced (fun i _ => cap i) keep (zero_lt_one.trans_le one))

/-- Strict thresholds allow prices in a noncomplete field. -/
theorem Resolves.wealth_iff (settle : Resolves W eval) (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ) (A : R) :
    (∃ P m K, 0 ≤ K ∧ K < A ∧ WealthAt W eval P m K) ↔
      ∃ m D, 1 ≤ D ∧ D-1 < A ∧ PersistsAt W eval m D := by
  constructor
  · rintro ⟨P, m, K, nn, lt, bound⟩
    obtain ⟨s, _, test⟩ := packing_of_depth (variation_of_li (bound.protects cap))
      (m := m) (fun _ hi => one_day_of_wealth bound hi) nn (half_pos (sub_pos.mpr lt))
    exact ⟨s, _, by linarith, by linarith, test.persistsAt (by linarith) (fun i _ => live i)⟩
  rintro ⟨m, D, one, lt, keep⟩
  have bal := settle.balanced (fun i _ => cap i) keep (zero_lt_one.trans_le one)
  rcases access with count | lub
  · exact (wealth_threshold_iff cap A).mpr ⟨m, D, one, lt, bal⟩
  obtain ⟨p, bound⟩ := bal.fixed_wealth lub (fun i _ => cap i) one
  exact ⟨fun _ => p, m, D-1, sub_nonneg.mpr one, lt, bound⟩

end Rati.LogicalInduction.Universal
