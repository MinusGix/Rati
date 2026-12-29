/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalBinaryTests

/-!
# Agreement collapses to exact settlement for binary tests

If two-valued portfolios distinguish the payoff profiles, persistence
and resolution imply that a single finite date settles every claim.
The stream can keep shrinking. It need never pick a unique world.
Every feasible price path is eventually the same constant vector.

The two-value assumption applies to the distinguishing tests only.
For Boolean claims, single shares suffice. Arbitrary pairs of amounts,
possibly different for each claim, suffice too.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R}
  {P Q : Market Φ R} {m : ℕ}

/-- From one date on, the worlds still possible agree on every claim. -/
def OneProfile (W : WorldStream World) (eval : World → Φ → R) : Prop :=
  ∃ m, ∀ w ∈ W.atDay m, ∀ v ∈ W.atDay m, eval w = eval v

theorem OneProfile.contracts (one : OneProfile W eval) : Contracts W eval := by
  obtain ⟨t, same⟩ := one
  refine ⟨0, t, fun i hi q _ w hw v hv => ?_⟩
  rw [same w (W.anti hi hw) v (W.anti hi hv), sub_self]
  norm_num

omit [IsStrictOrderedRing R] in
theorem OneProfile.resolves (one : OneProfile W eval) : Resolves W eval := by
  obtain ⟨t, same⟩ := one
  refine fun i q _ ε pos => ⟨max i t, le_max_left .., fun w hw v hv => ?_⟩
  rw [same w (W.anti (le_max_right ..) hw) v (W.anti (le_max_right ..) hv), sub_self]
  exact pos.le

/-- One round of simultaneous halving removes every remaining distinction
between profiles. This needs neither a safe price path nor persistence. -/
theorem BinaryTests.contracts_iff (tests : BinaryTests (W.atDay m) eval) :
    Contracts W eval ↔ OneProfile W eval := by
  refine ⟨?_, OneProfile.contracts⟩
  rintro ⟨L, t, halve⟩
  let i := max m t
  refine ⟨i + L, fun w hw v hv => ?_⟩
  by_contra ne
  have sub := W.anti (Nat.le_add_right i L)
  obtain ⟨q, two, diff⟩ := tests.mono (W.anti (le_max_left m t)) w (sub hw) v (sub hv) ne
  obtain ⟨r, width, wide⟩ := two.unit (sub hw) (sub hv) diff
  exact wide _ ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩ (halve i (le_max_right ..) r width)

/-- The uniform date comes from persistence. Each distinguishing portfolio
may be tested for resolution at a different later date. -/
theorem BinaryTests.resolves_iff (tests : BinaryTests (W.atDay m) eval)
    (keep : Persists W eval) : Resolves W eval ↔ OneProfile W eval := by
  refine ⟨fun resolve => ?_, OneProfile.resolves⟩
  obtain ⟨t, retain⟩ := keep.two_values
  let i := max m t
  refine ⟨i, fun w hw v hv => ?_⟩
  by_contra ne
  obtain ⟨q, two, diff⟩ := tests.mono (W.anti (le_max_left m t)) w hw v hv ne
  obtain ⟨r, width, wide⟩ := two.unit hw hv diff
  obtain ⟨n, hn, small⟩ := resolve i r width (1 / 2) (by norm_num)
  have later := retain i (le_max_right ..) n hn q two
  exact wide _ (later w hw) (later v hv) small

/-- Every eventually feasible market posts the same constant vector
on a tail. Different markets can take different times to get there. -/
theorem OneProfile.prices (one : OneProfile W eval) (live : ∀ i, (W.atDay i).Nonempty) :
    ∃ p : Φ → R, (∃ m, ∀ w ∈ W.atDay m, eval w = p) ∧
      ∀ P, Feasible W eval P → ∃ n, ∀ i ≥ n, P i = p := by
  obtain ⟨t, same⟩ := one
  obtain ⟨w, hw⟩ := live t
  refine ⟨eval w, ⟨t, fun v hv => same v hv w hw⟩, ?_⟩
  rintro P ⟨n, respects⟩
  refine ⟨max n t, fun i hi => ?_⟩
  have low (q : Portfolio Φ R) : value (eval w) q ≤ value (P i) q := by
    refine respects i ((le_max_left ..).trans hi) q _ (fun v hv => ?_) (live i)
    rw [same v (W.anti ((le_max_right ..).trans hi) hv) w hw]
  have eq (q : Portfolio Φ R) : value (P i) q = value (eval w) q := by
    refine le_antisymm ?_ (low q)
    simpa using low (-q)
  funext x
  simpa using eq (Finsupp.single x 1)

/-- One profile gives persistence with factor one. -/
theorem OneProfile.persists (one : OneProfile W eval) : Persists W eval := by
  by_cases live : ∀ i, (W.atDay i).Nonempty
  · obtain ⟨m, same⟩ := one
    refine ⟨m, 1, le_rfl, fun i hi n hn q b B _ high w hw => ?_⟩
    obtain ⟨v, hv⟩ := live n
    rw [same w (W.anti hi hw) v (W.anti (hi.trans hn) hv), one_mul]
    exact sub_le_sub (high v hv) le_rfl
  obtain ⟨n, empty⟩ := not_forall.mp live
  exact ⟨n, 1, le_rfl, fun _ hi _ _ _ _ _ _ _ w hw => (empty ⟨w, W.anti hi hw⟩).elim⟩

theorem contracts_iff_one_profile
    (bit : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    Contracts W eval ↔ OneProfile W eval :=
  (BinaryTests.of_bits bit).contracts_iff

theorem resolves_iff_one_profile
    (bit : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1)
    (keep : Persists W eval) : Resolves W eval ↔ OneProfile W eval :=
  (BinaryTests.of_bits bit).resolves_iff keep

/-- Once quotes are exact, all later trades have zero profit at every
still possible world. The local condition controls the finite prefix. -/
theorem safe_of_exact_tail (caps : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (exactAfter : ∃ m, ∀ i ≥ m, ∀ w ∈ W.atDay i, P i = eval w) :
    IsLogicalInductorStream W eval Set.univ P := by
  obtain ⟨m, price⟩ := exactAfter
  suffices h : TailBound W eval (fun _ => Set.univ) P from fun T _ =>
    li_of_local_tail (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) caps h T (fun _ => trivial)
  refine ⟨m, 1, le_rfl, fun T _ late n _ w hw => ?_⟩
  have zero (i) (hi : i ∈ Finset.range (n + 1)) : dayProfit P eval T w i = 0 := by
    rcases lt_or_ge i m with lt | le
    · simp [dayProfit, late i lt]
    have sub := W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [dayProfit, profit_value, price i le w (sub hw), sub_self]
  rw [worldProfit, Finset.sum_eq_zero zero]
  exact zero_le_one

variable [Archimedean R]

/-- Complete classification on a live stream with one eventual profile.
The local payoff condition is automatic for individually bounded claims. -/
theorem OneProfile.safe_paths (one : OneProfile W eval) (live : ∀ i, (W.atDay i).Nonempty) :
    ∃ p : Φ → R, (∃ m, ∀ w ∈ W.atDay m, eval w = p) ∧
      ∀ P, IsLogicalInductorStream W eval Set.univ P ↔
        (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ ∃ n, ∀ i ≥ n, P i = p := by
  obtain ⟨p, final, price⟩ := one.prices live
  refine ⟨p, final, fun P => ⟨fun safe => ⟨(unrestricted_iff.mp safe).1,
    price P (daily_of_safe safe).feasible⟩, ?_⟩⟩
  rintro ⟨caps, n, tail⟩
  obtain ⟨t, same⟩ := final
  apply safe_of_exact_tail caps
  exact ⟨max n t, fun i hi w hw => (tail i ((le_max_left ..).trans hi)).trans
    (same w (W.anti ((le_max_right ..).trans hi) hw)).symm⟩

/-- Both entire price vectors eventually agree on every date, with a
common cutoff for all claims. -/
theorem OneProfile.identical (one : OneProfile W eval) (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) :
    ∃ n, ∀ i ≥ n, P i = Q i := by
  obtain ⟨_, _, price⟩ := one.prices live
  obtain ⟨a, left⟩ := price P (daily_of_safe psafe).feasible
  obtain ⟨b, right⟩ := price Q (daily_of_safe qsafe).feasible
  exact ⟨max a b, fun i hi =>
    (left i ((le_max_left ..).trans hi)).trans (right i ((le_max_right ..).trans hi)).symm⟩

theorem BinaryTests.consensus_iff (tests : BinaryTests (W.atDay m) eval)
    (access : Countable Φ ∨ HasSuprema R) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Consensus W eval ↔ OneProfile W eval :=
  (consensus_iff_resolves access live safe).trans (tests.resolves_iff (persists_of_safe safe))

theorem consensus_iff_one_profile
    (bit : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1)
    (access : Countable Φ ∨ HasSuprema R) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Consensus W eval ↔ OneProfile W eval :=
  (BinaryTests.of_bits bit).consensus_iff access live safe

theorem consensus_iff_contracts_of_bits
    (bit : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1)
    (access : Countable Φ ∨ HasSuprema R) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Consensus W eval ↔ Contracts W eval :=
  (consensus_iff_one_profile bit access live safe).trans (contracts_iff_one_profile bit).symm

/-- Under resolution, persistence is the whole existence question for
Boolean claims. No countability or completeness assumption is needed. -/
theorem exists_iff_persists_of_bits
    (bit : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1)
    (live : ∀ i, (W.atDay i).Nonempty) (resolve : Resolves W eval) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔ Persists W eval := by
  refine ⟨fun ⟨_, safe⟩ => persists_of_safe safe, fun keep => ?_⟩
  obtain ⟨p, _, iff⟩ := ((resolves_iff_one_profile bit keep).mp resolve).safe_paths live
  refine ⟨fun _ => p, (iff _).mpr ⟨fun n => finiteUpside_of_initial ?_ n,
    0, fun _ _ => rfl⟩⟩
  intro x
  refine ⟨1, fun w hw => ?_⟩
  rcases bit w hw x with h | h <;> simp [h]

/-- Requiring a safe witness excludes vacuous consensus. -/
theorem inhabited_consensus_iff_one_profile
    (bit : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1)
    (access : Countable Φ ∨ HasSuprema R) (live : ∀ i, (W.atDay i).Nonempty) :
    ((∃ P, IsLogicalInductorStream W eval Set.univ P) ∧ Consensus W eval) ↔ OneProfile W eval := by
  refine ⟨fun ⟨⟨_, safe⟩, agree⟩ => (consensus_iff_one_profile bit access live safe).mp agree,
    fun one => ⟨?_, one.resolves.consensus live⟩⟩
  exact (exists_iff_persists_of_bits bit live one.resolves).mpr one.persists

end Rati.LogicalInduction.Universal
