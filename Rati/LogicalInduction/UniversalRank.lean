/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFiniteRank
import Rati.LogicalInduction.UniversalRealization

/-!
# Number of independent bounded directions, with changing dictionaries

Countability is only needed after taking the space of bounded payoffs
modulo constants. It suffices to span that space on arbitrarily late
dates, with no uniform choice of dictionary. A uniform finite number
of entries eliminates all the tests on a single date.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {ι : Type*} {books : ι → Portfolio Φ R} {Z : Market ι R}

/-- A dictionary indexed by ι, possibly different at each visit.
Only the visits have to be arbitrarily late. -/
def SpannedOften (W : WorldStream World) (eval : World → Φ → R) (ι : Type*) : Prop :=
  ∀ k : ℕ, ∃ n ≥ k, ∃ f : ι → Portfolio Φ R, Spans (W.atDay n) eval f

omit [IsStrictOrderedRing R] in
theorem spannedOften_self (W : WorldStream World) (eval : World → Φ → R) :
    SpannedOften W eval Φ := fun k => ⟨k, le_rfl, _, spans_singletons _ _⟩

omit [IsStrictOrderedRing R] in
theorem Tracks.earlier (track : Tracks C (W.atDay n) eval ε p) (le : i ≤ n) :
    Tracks C (W.atDay i) eval ε p :=
  fun _ _ low _ nn width => track _ _ low _ nn (width.mono (W.anti le))

theorem SpannedOften.approximable [Archimedean R] [Countable ι]
    (span : SpannedOften W eval ι) (live : ∀ n, (W.atDay n).Nonempty)
    (ok : Coherent C) (valid : ∀ i ≥ m, Valid C (W.atDay i) eval) :
    Approximable W eval m C := by
  intro i hi _ ε he
  obtain ⟨n, late, f, spans⟩ := span i
  obtain ⟨p, h⟩ := ok.tracks_of_dictionary (valid n (hi.trans late)) (live n) spans he
  exact ⟨p, h.earlier late⟩

theorem SpannedOften.realizable_iff [Archimedean R] [Countable ι]
    (span : SpannedOften W eval ι) (live : ∀ n, (W.atDay n).Nonempty)
    (pos : 0 < D) : Realizable W eval m D ↔ Balanced W eval m D := by
  refine ⟨Realizable.balanced, fun test => ?_⟩
  obtain ⟨C, ok, tc, cover⟩ := test.decide
  exact ⟨C, ok, tc, cover, span.approximable live ok fun i hi =>
    cover.valid ok pos hi (live i)⟩

/-- No cardinality bound on the full language or on any one set of worlds. -/
theorem SpannedOften.exists_iff [Archimedean R] [Countable ι]
    (span : SpannedOften W eval ι) (live : ∀ n, (W.atDay n).Nonempty) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
        ∃ m : ℕ, ∃ D : R, 1 ≤ D ∧ Balanced W eval m D := by
  rw [exists_iff_realizable]
  refine and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun one => ?_
  exact span.realizable_iff live (zero_lt_one.trans_le one)

/-- A bound on the number of concepts on the selected dates gives
a quantitative mixed-date test, for any ordered field. -/
theorem SpannedOften.balanced [Fintype ι] (span : SpannedOften W eval ι)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (pos : 0 < D) (keep : PersistsAt W eval m D) :
    Balanced W eval m (D*(Fintype.card ι + 1 : R)) := by
  refine keep.balanced ?_ pos (by positivity)
  intro k hk
  obtain ⟨n, hn, f, spans⟩ := span k
  exact ⟨n, hn, spans.onDate (cap n (hk.trans hn)) m⟩

/-- With a finite bound, only two dates and one portfolio at a time
are needed, even when that portfolio never resolves. -/
theorem SpannedOften.finite_iff [Archimedean R] [Finite ι]
    (span : SpannedOften W eval ι) (live : ∀ n, (W.atDay n).Nonempty) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Persists W eval := by
  refine ⟨fun ⟨_, safe⟩ => ⟨(unrestricted_iff.mp safe).1, persists_of_safe safe⟩, ?_⟩
  rintro ⟨cap, m, D, one, keep⟩
  let := Fintype.ofFinite ι
  apply (span.exists_iff live).mpr
  exact ⟨cap, m, _, one_le_mul_of_one_le_of_one_le one (by simp),
    span.balanced (fun i _ => cap i) (zero_lt_one.trans_le one) keep⟩

theorem finite_claims_iff [Archimedean R] [Finite Φ]
    (live : ∀ n, (W.atDay n).Nonempty) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Persists W eval := by
  exact (spannedOften_self W eval).finite_iff live

end Rati.LogicalInduction.Universal
