/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFutureFloors
import Rati.LogicalInduction.UniversalTwoDates

/-!
# Which resolving evidence admits prices over the given field?

Approximation of a deep decision system becomes the same as approximating
every future floor. This gives a criterion with neither traders, moving
prices, nor cuts as inputs. Each test considers a single date and one
tolerance at a time. Even the date can be chosen arbitrarily far out.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}

omit [IsStrictOrderedRing R] in
/-- An earlier certified floor still holds on the later tail. -/
theorem FutureFit.earlier (h : FutureFit W eval n ε p) (le : i ≤ n) :
    FutureFit W eval i ε p := by
  intro q d nn width t _ b low
  exact h q d nn (width.mono (W.anti le)) (max n t) (le_max_left ..) b
    (fun v hv => low v (W.anti (le_max_right ..) hv))

omit [IsStrictOrderedRing R] in
theorem Tracks.futureFit (track : Tracks C (W.atDay i) eval ε p)
    (valid : ∀ n ≥ m, Valid C (W.atDay n) eval) :
    FutureFit W eval i ε p := by
  intro q d nn width t _ b low
  exact track q b (valid (max m t) (le_max_left ..) q b
    (fun v hv => low v (W.anti (le_max_right ..) hv))) d nn width

/-- Any consistent lower comparison is approximated from below by
future floors. This uses only resolution, with no rate assumption. -/
theorem Resolves.future_floor (settle : Resolves W eval) (ok : Coherent C)
    (valid : ∀ n ≥ m, Valid C (W.atDay n) eval) (low : (q, b) ∈ C)
    (nn : 0 ≤ d) (width : Spread (W.atDay i) eval q d) (slack : 0 < ε) :
    ∃ n ≥ i, ∀ w ∈ W.atDay n, b - ε ≤ value (eval w) q := by
  obtain ⟨j, late, small⟩ := settle.range width nn slack
  refine ⟨max j m, late.trans (le_max_left ..), fun w hw => ?_⟩
  have hi : (-q, -(value (eval w) q + ε)) ∈ C := by
    refine valid (max j m) (le_max_right ..) _ _ ?_
    intro v hv
    rw [value_neg, neg_le_neg_iff]
    exact sub_le_iff_le_add'.mp (small v (W.anti (le_max_left ..) hv)
      w (W.anti (le_max_left ..) hw))
  exact sub_le_iff_le_add.mpr (ok.compare low hi)

/-- There is no loss in the precision, even at zero tolerance. -/
theorem Resolves.tracks_iff (settle : Resolves W eval) (ok : Coherent C)
    (valid : ∀ n ≥ m, Valid C (W.atDay n) eval) :
    Tracks C (W.atDay i) eval ε p ↔ FutureFit W eval i ε p := by
  refine ⟨fun track => track.futureFit valid, fun fit q b low d nn width => ?_⟩
  by_contra! gap
  obtain ⟨n, hn, h⟩ := settle.future_floor ok valid low nn width (half_pos (sub_pos.mpr gap))
  linarith [fit q d nn width n hn _ h]

/-- Approximate every eventual lower bound on each currently bounded
direction, uniformly in units of its current spread. -/
def FutureQuotes (W : WorldStream World) (eval : World → Φ → R) : Prop :=
  ∀ i, ∀ ε : R, 0 < ε → ∃ p, FutureFit W eval i ε p

omit [IsStrictOrderedRing R] in
theorem futureQuotes_iff :
    FutureQuotes W eval ↔ ∀ k, ∀ ε : R, 0 < ε → ∃ n ≥ k, ∃ p, FutureFit W eval n ε p := by
  refine ⟨fun h i ε pos => ⟨i, le_rfl, h i ε pos⟩, fun h i ε pos => ?_⟩
  obtain ⟨_, late, p, fit⟩ := h i ε pos
  exact ⟨p, fit.earlier late⟩

theorem Realizable.futureQuotes (test : Realizable W eval m D) (pos : 0 < D)
    (live : ∀ n, (W.atDay n).Nonempty) : FutureQuotes W eval := by
  obtain ⟨C, ok, _, cover, approx⟩ := test
  intro i ε he
  obtain ⟨p, track⟩ := approx (max i m) (le_max_right ..) (live _) ε he
  exact ⟨p, (track.futureFit (m := m) fun n hn =>
    cover.valid ok pos hn (live n)).earlier (le_max_left ..)⟩

theorem Resolves.realizable_iff (settle : Resolves W eval)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (live : ∀ n, (W.atDay n).Nonempty) (pos : 0 < D) :
    Realizable W eval m D ↔ PersistsAt W eval m D ∧ FutureQuotes W eval := by
  refine ⟨fun test => ⟨test.balanced.persistsAt pos (fun i _ => live i),
    test.futureQuotes pos live⟩, ?_⟩
  rintro ⟨keep, quotes⟩
  obtain ⟨C, ok, tc, cover⟩ := (settle.balanced cap keep pos).decide
  refine ⟨C, ok, tc, cover, fun i _ _ ε he => ?_⟩
  obtain ⟨p, fit⟩ := quotes i ε he
  exact ⟨p, (settle.tracks_iff ok (m := m) fun n hn => cover.valid ok pos hn (live n)).mpr fit⟩

/-- At zero error, the same quote must work at all dates. Only
directions which admit a certified floor matter. -/
theorem Resolves.common_iff (settle : Resolves W eval)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (live : ∀ n, (W.atDay n).Nonempty) (one : 1 ≤ D) :
    (∀ i ≥ m, Centered (W.atDay i) eval p (D-1)) ↔
      PersistsAt W eval m D ∧ (∀ i, FutureFit W eval i 0 p) := by
  have pos := zero_lt_one.trans_le one
  constructor
  · intro center
    refine ⟨(balanced_of_common pos center).persistsAt pos (fun i _ => live i),
      fun i q d _ _ n _ b low => ?_⟩
    have check := (center _ (le_max_left m n)).respects (sub_nonneg.mpr one)
      (Within.refl _ _ _ (by positivity)) q b
      (fun w hw => low w (W.anti (le_max_right ..) hw)) (live _)
    simpa using check
  rintro ⟨keep, quotes⟩
  obtain ⟨C, ok, _, cover⟩ := (settle.balanced cap keep pos).decide
  apply (common_iff_ticket pos).mpr
  intro t
  obtain ⟨B, high⟩ := cap _ t.late _ trivial _ t.valid
  have nn := sub_nonneg.mpr ((t.valid _ t.possible).trans (high _ t.possible))
  have track := (settle.tracks_iff ok (m := m) fun n hn =>
    cover.valid ok pos hn (live n)).mpr (quotes t.day)
  simpa using track _ _ (cover t) _ nn
    (fun _ ha _ hb => sub_le_sub (high _ ha) (t.valid _ hb))

/-- The full existence test for resolving live streams. Persistence
controls the needed margin. The static approximation condition is
independent of the chosen persistence factor. -/
theorem Resolves.exists_iff_future [Archimedean R] (settle : Resolves W eval)
    (live : ∀ n, (W.atDay n).Nonempty) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
        Persists W eval ∧ FutureQuotes W eval := by
  rw [exists_iff_realizable]
  constructor
  · rintro ⟨cap, m, D, one, test⟩
    have pos := zero_lt_one.trans_le one
    exact ⟨cap, ⟨m, D, one, test.balanced.persistsAt pos (fun i _ => live i)⟩,
      test.futureQuotes pos live⟩
  rintro ⟨cap, ⟨m, D, one, keep⟩, quotes⟩
  exact ⟨cap, m, D, one,
    (settle.realizable_iff (fun i _ => cap i) live (zero_lt_one.trans_le one)).mpr
      ⟨keep, quotes⟩⟩

end Rati.LogicalInduction.Universal
