/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRealization
import Rati.LogicalInduction.UniversalChanges

/-!
# Which differences between price cuts are observable?

There can be many extensions of eventual price inequalities. On a
bounded trading direction the only distinction that matters is a
strict gap between a lower bound and an opposing upper bound. This
classifies agreement for arbitrary languages, including those whose
cuts cannot all be rounded over the given field.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}

/-- A lower demand in one cone never exceeds an upper demand in the
other on a direction that has bounded range on any date. -/
def Compatible (W : WorldStream World) (eval : World → Φ → R)
    (C E : QuoteCone Φ R) : Prop :=
  ∀ i q d, 0 ≤ d → Spread (W.atDay i) eval q d →
    ∀ b c : R, (q, b) ∈ C → (-q, -c) ∈ E → b ≤ c

theorem Coherent.compatible (ok : Coherent C) (W : WorldStream World) (eval : World → Φ → R) :
    Compatible W eval C C := fun _ _ _ _ _ _ _ => ok.compare

theorem Compatible.symm (h : Compatible W eval C E) : Compatible W eval E C := by
  intro i q d nn width b c low high
  exact neg_le_neg_iff.mp (h i _ d nn width.neg (-c) (-b) high (by simpa))

/-- Moving a test to the other decision system uses no extra tolerance.
An infinitesimal change in the strictness of a cut is invisible. -/
theorem Compatible.tracks (h : Compatible W eval C E) (tc : Decides E)
    (test : Tracks E (W.atDay i) eval ε p) :
    Tracks C (W.atDay i) eval ε p := by
  intro q b low d nn width
  by_contra! gap
  let c := (b + (value p q + ε*d))/2
  rcases tc q c with left | right
  · have le := test q c left d nn width
    unfold c at le
    linarith
  have le := h i q d nn width b c low right
  unfold c at le
  linarith

/-- Distinguishing just one bounded direction refutes even convergence
of the two markets in relative units. -/
theorem Follows.compatible (h : Follows W eval P C) (k : Follows W eval Q E)
    (live : ∀ n, (W.atDay n).Nonempty) (near : Approaches W eval P Q) :
    Compatible W eval C E := by
  intro i q d nn width b c low high
  by_contra! gap
  let e := (b-c)/(3*d+1)
  have he : 0 < e := by unfold e; positivity
  have eq : e*(3*d+1) = b-c := div_mul_cancel₀ _ (by positivity)
  obtain ⟨m, before⟩ := h e he
  obtain ⟨n, after⟩ := k e he
  obtain ⟨j, small⟩ := near e he
  let z := i + m + n + j
  have range := width.mono (W.anti (show i ≤ z by unfold z; omega))
  have left := before z (by unfold z; omega) (live _) _ _ low d nn range
  have right := after z (by unfold z; omega) (live _) _ _ high d nn range.neg
  rw [value_neg] at right
  have total := (le_abs_self _).trans (small z (by unfold z; omega) q d nn range)
  linarith

theorem Follows.approaches_iff (h : Follows W eval P C) (k : Follows W eval Q E)
    (tc : Decides C) (te : Decides E) (live : ∀ n, (W.atDay n).Nonempty) :
    Approaches W eval P Q ↔ Compatible W eval C E := by
  refine ⟨h.compatible k live, fun agree ε pos => ?_⟩
  obtain ⟨m, before⟩ := h _ (half_pos pos)
  obtain ⟨n, after⟩ := k _ (half_pos pos)
  refine ⟨max m n, fun i hi q d nn width => ?_⟩
  have qtest := agree.tracks te (after i ((le_max_right ..).trans hi) (live i))
  have ptest := before i ((le_max_left ..).trans hi) (live i)
  exact (tc.distance qtest ptest nn width nn width).trans_eq (by ring)

/-- A tail-wide family of deep comparisons with separate approximations
in the given price field. -/
def Attainable (W : WorldStream World) (eval : World → Φ → R)
    (C : QuoteCone Φ R) : Prop :=
  Coherent C ∧ Decides C ∧ ∃ m D, 1 ≤ D ∧ Covers W eval m D C ∧ Approximable W eval m C

variable [Archimedean R]

/-- Every sequence of geometrically accurate quotes for an attainable
system gives a safe market following it. Choices can be made separately
on each date, possibly subject to additional constraints. -/
theorem Attainable.realize (a : Attainable W eval C)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (track : ∀ i ≥ m, (W.atDay i).Nonempty →
      Tracks C (W.atDay i) eval (1 * (1 / 2 : R) ^ (i + 1)) (P i)) :
    IsLogicalInductorStream W eval Set.univ P ∧ Follows W eval P C := by
  obtain ⟨_, tc, _, _, one, cover, _⟩ := a
  have var : FiniteVariation W eval P :=
    ⟨m, 2*1, tc.variation zero_le_one track⟩
  have h : Follows W eval P C := by
    intro ε pos
    obtain ⟨j, small⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1/2 : R) < 1)
    refine ⟨max m j, fun i hi live q b low d nn width => ?_⟩
    have lim := track i ((le_max_left ..).trans hi) live q b low d nn width
    apply lim.trans
    rw [one_mul]
    have le : j ≤ i+1 := ((le_max_right ..).trans hi).trans (Nat.le_succ _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) le).trans small.le) nn)
  exact ⟨unrestricted_iff.mpr ⟨cap, h.depth cover cap one, var⟩, h⟩

/-- Every attainable decision system really occurs. Approximating it
geometrically is enough to pay for all overnight movement. -/
theorem Attainable.market (a : Attainable W eval C)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    ∃ P, IsLogicalInductorStream W eval Set.univ P ∧ Follows W eval P C := by
  obtain ⟨m, _, _, _, approx⟩ := a.2.2
  have quotes (i : ℕ) : ∃ p, m ≤ i → (W.atDay i).Nonempty →
      Tracks C (W.atDay i) eval (1 * (1 / 2 : R) ^ (i + 1)) p := by
    by_cases h : m ≤ i ∧ (W.atDay i).Nonempty
    · obtain ⟨p, hp⟩ := approx i h.1 h.2 _ (by positivity : 0 < 1 * (1 / 2 : R) ^ (i + 1))
      exact ⟨p, fun _ _ => hp⟩
    exact ⟨0, fun hi live => (h ⟨hi, live⟩).elim⟩
  choose P track using quotes
  exact ⟨P, a.realize cap track⟩

theorem attainable_of_safe (safe : IsLogicalInductorStream W eval Set.univ P) :
    ∃ C, Attainable W eval C ∧ Follows W eval P C := by
  obtain ⟨_, ⟨_, _, one, deep⟩, var⟩ := unrestricted_iff.mp safe
  obtain ⟨m, _, C, ok, tc, cover, h, approx⟩ :=
    follows_of_depth var deep (zero_le_one.trans one) zero_lt_one
  exact ⟨C, ⟨ok, tc, m, _, by linarith, cover, approx⟩, h⟩

/-- Exact consensus criterion without any restriction on the size of
the language or any assumption that all cuts admit approximation. -/
theorem consensus_iff_compatible (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    Consensus W eval ↔
    ∀ C E, Attainable W eval C → Attainable W eval E → Compatible W eval C E := by
  constructor
  · intro all C E a b
    obtain ⟨P, safe, h⟩ := a.market cap
    obtain ⟨Q, safe', k⟩ := b.market cap
    exact h.compatible k live (all P Q safe safe')
  intro all P Q safe safe'
  obtain ⟨C, a, h⟩ := attainable_of_safe safe
  obtain ⟨E, b, k⟩ := attainable_of_safe safe'
  exact (h.approaches_iff k a.2.1 b.2.1 live).mpr (all C E a b)

end Rati.LogicalInduction.Universal
