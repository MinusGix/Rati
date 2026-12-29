/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalExistence
import Rati.LogicalInduction.UniversalFixedTests

/-!
# Exactly which systems of price cuts can be learned?

Finite cancellation tests always give a coherent decision of every
comparison. They need not give quotes in the original field, even
approximately. We characterize the missing condition for arbitrary
languages and Archimedean fields. Only one system of cuts needs to
admit static approximations at each date separately. No prior sequence
of prices or common rate of convergence is required.

Conversely a safe path supplies its own system of cuts. We never take
a scalar limit or assume that one world survives forever.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}

/-- Each finite error tolerance eventually works simultaneously on all
portfolios. Scale each error by the spread on the day of the quote. -/
def Follows (W : WorldStream World) (eval : World → Φ → R)
    (P : Market Φ R) (C : QuoteCone Φ R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ m : ℕ, ∀ i ≥ m, (W.atDay i).Nonempty →
    Tracks C (W.atDay i) eval ε (P i)

/-- Exact eventual inequalities need not decide a cut at its boundary. -/
def eventual (P : Market Φ R) : QuoteCone Φ R :=
  {z | ∃ m : ℕ, ∀ i ≥ m, z.2 ≤ value (P i) z.1}

theorem coherent_eventual (P : Market Φ R) : Coherent (eventual P) := by
  constructor
  · intro b
    exact ⟨fun ⟨m, h⟩ => by simpa using h m le_rfl,
      fun h => ⟨0, fun _ _ => by simpa⟩⟩
  · rintro q r b t ⟨m, left⟩ ⟨n, right⟩
    refine ⟨max m n, fun i hi => ?_⟩
    simpa only [value_add] using add_le_add (left i ((le_max_left ..).trans hi))
      (right i ((le_max_right ..).trans hi))
  rintro q b ⟨m, h⟩ a ha
  refine ⟨m, fun i hi => ?_⟩
  simpa only [value_smul] using mul_le_mul_of_nonneg_left (h i hi) ha

/-- On bounded positions *every* coherent extension obeys the current
variation bound. The other positions cost nothing in this estimate. -/
theorem VariationAt.tracks (var : VariationAt W eval P i V)
    (live : ∀ n, (W.atDay n).Nonempty)
    (ok : Coherent C) (extendsP : eventual P ⊆ C) :
    Tracks C (W.atDay i) eval V (P i) := by
  intro q b mem d hd width
  apply ok.compare mem
  apply extendsP
  refine ⟨i, fun n hn => ?_⟩
  change -(value (P i) q + V*d) ≤ value (P n) (-q)
  rw [value_neg, neg_le_neg_iff]
  linarith [(abs_le.mp (var.distance_nonneg hn (live n) hd width)).2]

omit [IsStrictOrderedRing R] in
theorem Follows.approximable (h : Follows W eval P C)
    (live : ∀ i, (W.atDay i).Nonempty) (m : ℕ) : Approximable W eval m C := by
  intro i _ _ ε hε
  obtain ⟨j, hj⟩ := h ε hε
  refine ⟨P (max i j), fun q b mem d nn width => ?_⟩
  exact hj _ (le_max_right ..) (live _) q b mem d nn (width.mono (W.anti (le_max_left ..)))

variable [Archimedean R]

theorem FiniteVariation.follows (finite : FiniteVariation W eval P)
    (live : ∀ n, (W.atDay n).Nonempty)
    (ok : Coherent C) (extendsP : eventual P ⊆ C) : Follows W eval P C := by
  intro ε pos
  obtain ⟨m, _, var⟩ := finite.small 0 pos
  exact ⟨m, fun _ hi _ => (var.later hi).tracks live ok extendsP⟩

/-- The cut system is independent of the allowed slack on depth. -/
theorem FiniteVariation.covers (finite : FiniteVariation W eval P)
    (live : ∀ n, (W.atDay n).Nonempty)
    (deep : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K) (nn : 0 ≤ K)
    (slack : 0 < ε) : ∃ j ≥ m, Covers W eval j (K+ε+1) (eventual P) := by
  obtain ⟨j, late, center⟩ := simultaneous_depth finite deep nn slack
  refine ⟨j, late, fun t => ⟨t.day, fun n hn => ?_⟩⟩
  exact (t.demand_le (by positivity)).mpr
    (centered_floor_iff.mp (center n (t.late.trans hn) (live n) _ t.late hn)
      t.shares t.floor t.valid _ t.possible)

/-- A safe market follows a common system of uniformly deep cuts. -/
theorem follows_of_depth (finite : FiniteVariation W eval P)
    (deep : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K) (nn : 0 ≤ K)
    (slack : 0 < ε) :
    ∃ j ≥ m, ∃ C : QuoteCone Φ R, Coherent C ∧ Decides C ∧
      Covers W eval j (K+ε+1) C ∧ Follows W eval P C ∧ Approximable W eval j C := by
  obtain ⟨C, sub, ok, decide⟩ := (coherent_eventual P).decide
  by_cases live : ∀ i, (W.atDay i).Nonempty
  · obtain ⟨j, late, cover⟩ := finite.covers live deep nn slack
    have follow := finite.follows live ok sub
    exact ⟨j, late, C, ok, decide, fun t => sub (cover t), follow, follow.approximable live j⟩
  obtain ⟨i, none⟩ := not_forall.mp live
  have gone (n : ℕ) (hn : i ≤ n) (h : (W.atDay n).Nonempty) : False :=
    none (h.mono (W.anti hn))
  exact ⟨max m i, le_max_left .., C, ok, decide, fun t =>
    (gone _ ((le_max_right ..).trans t.late) ⟨_, t.possible⟩).elim,
    fun _ _ => ⟨i, fun n hn h => (gone n hn h).elim⟩,
    fun n hn h => (gone n ((le_max_right ..).trans hn) h).elim⟩

theorem Follows.depth (h : Follows W eval P C) (cover : Covers W eval m D C)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (one : 1 ≤ D) :
    Depth W eval P := by
  have pos := zero_lt_one.trans_le one
  let ε := (1 / 2 : R) / (D * (D+1))
  obtain ⟨j, track⟩ := h ε (by unfold ε; positivity)
  refine ⟨max j m, D-1+1, by linarith, fun i hi q risk w hw => ?_⟩
  exact cover.centered ((le_max_right ..).trans hi)
    (track i ((le_max_left ..).trans hi) ⟨_, hw⟩) (cap i) pos zero_lt_one
    (by unfold ε; field_simp; exact le_rfl) q risk w hw

/-- A price path may be compared against any suitable cuts. Neither
exact scalar limits nor decidability of all price tests by the learner
are assumptions. -/
theorem safe_iff_follows :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧ FiniteVariation W eval P ∧
      ∃ m D C, 1 ≤ D ∧ Coherent C ∧ Decides C ∧ Covers W eval m D C ∧ Follows W eval P C := by
  rw [unrestricted_iff]
  refine ⟨?_, fun ⟨cap, var, _, _, _, one, _, _, cover, h⟩ =>
    ⟨cap, h.depth cover cap one, var⟩⟩
  rintro ⟨cap, ⟨_, K, one, deep⟩, var⟩
  obtain ⟨m, _, C, ok, tc, cover, follow, _⟩ :=
    follows_of_depth var deep (zero_le_one.trans one) zero_lt_one
  exact ⟨cap, var, m, _, C, by linarith, ok, tc, cover, follow⟩

/-- A strict threshold on cumulative wealth, for arbitrary languages
over arbitrary Archimedean ordered fields. -/
theorem wealth_iff_realizable (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ) (A : R) :
    (∃ P m K, 0 ≤ K ∧ K < A ∧ WealthAt W eval P m K) ↔
      ∃ m D, 1 ≤ D ∧ D-1 < A ∧ Realizable W eval m D := by
  constructor
  · rintro ⟨P, m, K, nn, lt, bound⟩
    obtain ⟨j, _, C, ok, tc, cover, _, approx⟩ :=
      follows_of_depth (variation_of_li (bound.protects cap)) (m := m)
        (fun _ hi => one_day_of_wealth bound hi) nn (half_pos (sub_pos.mpr lt))
    exact ⟨j, _, by linarith, by linarith, C, ok, tc, cover, approx⟩
  rintro ⟨m, D, one, lt, test⟩
  obtain ⟨P, h⟩ := test.wealth one (fun i _ => cap i) (half_pos (sub_pos.mpr lt))
  exact ⟨P, m, _, by linarith, by linarith, h⟩

/-- Exact existence with no countability or completeness assumption.
The approximation condition only involves separate static quotes. -/
theorem exists_iff_realizable :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
        ∃ m D, 1 ≤ D ∧ Realizable W eval m D := by
  constructor
  · rintro ⟨P, safe⟩
    obtain ⟨cap, ⟨_, K, one, deep⟩, var⟩ := unrestricted_iff.mp safe
    obtain ⟨m, _, C, ok, tc, cover, _, approx⟩ :=
      follows_of_depth var deep (zero_le_one.trans one) zero_lt_one
    exact ⟨cap, m, _, by linarith, C, ok, tc, cover, approx⟩
  rintro ⟨cap, m, D, one, test⟩
  obtain ⟨P, h⟩ := test.wealth one (fun i _ => cap i) zero_lt_one
  exact ⟨P, h.protects cap⟩

end Rati.LogicalInduction.Universal
