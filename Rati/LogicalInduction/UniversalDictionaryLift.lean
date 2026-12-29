/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDictionaryRead
import Rati.LogicalInduction.UniversalCutAgreement
import Rati.LogicalInduction.UniversalRank

/-!
# Lifting forecasts from a recurring dictionary

A safe market on a fixed list of portfolios specifies comparisons for
the full language. A claim's price is at least a threshold if on all
sufficiently late days a portfolio of books hedges the corresponding
loss. These conditions are coherent and, with persistence, eventually
cover all the required tickets. On any spanning date we can approximate
them at exactly the accuracy available on the books.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {ι : Type*} {books : ι → Portfolio Φ R} {Z : Market ι R}
  {u : Portfolio ι R}

namespace Dictionary

/-- Eventual lower bounds justified by a hedge, allowed to change
from one date to another. -/
def hedged (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) (Z : Market ι R) : QuoteCone Φ R :=
  {x | ∃ i : ℕ, ∀ n ≥ i, ∃ u, ∀ w ∈ W.atDay n,
    value (payoff eval books w) u - value (Z n) u ≤ value (eval w) x.1 - x.2}

theorem coherent_hedged (live : ∀ n, (W.atDay n).Nonempty)
    (ok : ∀ n ≥ m, Respects (W.atDay n) (payoff eval books) (Z n)) :
    Coherent (hedged W eval books Z) := by
  constructor
  · intro b
    constructor
    · rintro ⟨j, h⟩
      obtain ⟨u, hi⟩ := h (max j m) (le_max_left ..)
      have lim := ok (max j m) (le_max_right ..) (-u)
        (b - value (Z (max j m)) u) (by
          intro w hw
          have high := hi w hw
          simp only [value_zero] at high
          rw [value_neg]
          linarith) (live _)
      rw [value_neg] at lim
      linarith
    exact fun nn => ⟨0, fun _ _ => ⟨0, fun _ _ => by simpa⟩⟩
  · rintro q r b c ⟨i, left⟩ ⟨j, right⟩
    refine ⟨max i j, fun n hn => ?_⟩
    obtain ⟨u, hu⟩ := left n ((le_max_left ..).trans hn)
    obtain ⟨v, hv⟩ := right n ((le_max_right ..).trans hn)
    refine ⟨u + v, fun w hw => ?_⟩
    simp only [value_add]
    linarith [hu w hw, hv w hw]
  rintro q b ⟨i, h⟩ c hc
  refine ⟨i, fun n hn => ?_⟩
  obtain ⟨u, hu⟩ := h n hn
  refine ⟨c • u, fun w hw => ?_⟩
  simpa only [value_smul, mul_sub] using mul_le_mul_of_nonneg_left (hu w hw) hc

theorem restrict_hedged (sub : hedged W eval books Z ⊆ C) :
    eventual Z ⊆ pull C books := by
  rintro ⟨u, b⟩ ⟨i, h⟩
  change (Finsupp.linearCombination R books u, b) ∈ C
  apply sub
  refine ⟨i, fun n hn => ⟨u, fun w _ => ?_⟩⟩
  rw [value_combination]
  exact sub_le_sub_left (h n hn) _

/-- Each ticket can use its own date of first representation. Later
quotes of that representation pay a fraction of the original upside. -/
theorem EventuallySpans.covers (span : EventuallySpans W eval books)
    (cap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (keep : PersistsAt W eval m D) (pos : 0 < D)
    (deep : ∀ i ≥ n, Centered (W.atDay i) (payoff eval books) (Z i) K)
    (nn : 0 ≤ K) : Covers W eval m (D*(K+1)) (hedged W eval books Z) := by
  intro t
  obtain ⟨B, high⟩ := cap _ t.late _ trivial _ t.valid
  have width : Spread (W.atDay t.day) eval t.shares |B - t.floor| :=
    fun _ hw _ hv => (sub_le_sub (high _ hw) (t.valid _ hv)).trans (le_abs_self _)
  obtain ⟨j, late, u, a, rep⟩ := span _ _ _ (abs_nonneg _) width
  refine ⟨max j n, fun i hi => ?_⟩
  have le := (le_max_left ..).trans hi
  have fit := rep.later le
  have low (w) (hw : w ∈ W.atDay i) :
      t.floor - a ≤ value (payoff eval books w) u :=
    sub_le_iff_le_add'.mpr ((t.valid _ (W.anti (late.trans le) hw)).trans_eq (fit _ hw))
  have upper (w) (hw : w ∈ W.atDay i) :
      value (eval w) t.shares ≤ (K+1)*(a + value (Z i) u - t.floor) + t.floor := by
    rw [fit _ hw]
    linarith [centered_floor_iff.mp (deep i ((le_max_right ..).trans hi))
      _ _ low w hw]
  have bound := keep _ t.late _ (late.trans le) _ _ _ t.valid upper _ t.possible
  rw [add_sub_cancel_right, ← mul_assoc, mul_comm, ← div_le_iff₀ (by positivity)] at bound
  refine ⟨u, fun w hw => ?_⟩
  change _ ≤ value (eval w) t.shares - t.demand (D*(K+1))
  rw [Ticket.demand, fit w hw]
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem pull_decides (tc : Decides C) (books : ι → Portfolio Φ R) :
    Decides (pull C books) := by
  intro u b
  rcases tc (Finsupp.linearCombination R books u) b with h | h
  · exact .inl h
  right
  change (Finsupp.linearCombination R books (-u), -b) ∈ C
  rwa [map_neg]

omit [IsStrictOrderedRing R] in
theorem follows_read (h : Follows W eval P C) (books : ι → Portfolio Φ R) :
    Follows W (payoff eval books) (read P books) (pull C books) := by
  intro ε pos
  obtain ⟨m, track⟩ := h ε pos
  exact ⟨m, fun _ hi live => (track _ hi live).pull books⟩

/-- Any one approximation on a spanning date gives an approximation
on *all* earlier dates at the same relative tolerance. -/
theorem Recurrent.approximable (span : Recurrent W eval books)
    (live : ∀ n, (W.atDay n).Nonempty)
    (ok : Coherent C) (valid : ∀ i ≥ m, Valid C (W.atDay i) eval)
    (follows : Follows W (payoff eval books) Z (pull C books)) :
    Approximable W eval m C := by
  intro i hi _ ε pos
  obtain ⟨k, test⟩ := follows ε pos
  obtain ⟨n, late, rep⟩ := span (max k i)
  have le := (le_max_right ..).trans late
  obtain ⟨p, track, _⟩ := (rep.tracks_iff ok (valid n (hi.trans le))).mp
    (test n ((le_max_left ..).trans late) (live n))
  exact ⟨p, track.earlier le⟩

variable [Archimedean R]

/-- A common system of cuts is sufficient, whether or not the
dictionary determines all forecasts. -/
theorem lift_of_followed (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (a : Attainable W eval C)
    (h : Follows W (payoff eval books) Z (pull C books)) :
    ∃ P, IsLogicalInductorStream W eval Set.univ P ∧
      Approaches W (payoff eval books) (read P books) Z := by
  obtain ⟨P, full, follows⟩ := a.market cap
  have dec := pull_decides a.2.1 books
  exact ⟨P, full, ((follows_read follows books).approaches_iff h dec dec live).mpr
    ((a.1.pull books).compatible _ _)⟩

/-- One-sided static comparison test for extension of arbitrary forecasts. -/
theorem lift_iff (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P ∧
      Approaches W (payoff eval books) (read P books) Z) ↔
    ∃ C, Attainable W eval C ∧ Follows W (payoff eval books) Z (pull C books) := by
  refine ⟨?_, fun ⟨_, a, h⟩ => lift_of_followed live cap a h⟩
  rintro ⟨P, safe, near⟩
  obtain ⟨C, a, h⟩ := attainable_of_safe safe
  refine ⟨C, a, fun ε pos => ?_⟩
  obtain ⟨m, test⟩ := follows_read h books _ (half_pos pos)
  obtain ⟨n, small⟩ := near _ (half_pos pos)
  refine ⟨max m n, fun i hi here u b low d nn width => ?_⟩
  have d₁ := test i ((le_max_left ..).trans hi) here _ _ low _ nn width
  have d₂ := small i ((le_max_right ..).trans hi) _ _ nn width
  linarith [(abs_le.mp d₂).2]

/-- Lift the forecasts of *any particular* safe book market. The result
on the books agrees in the limit, uniformly over all bounded portfolios.
No size condition on either language and no completeness assumption. -/
theorem Recurrent.lift (span : Recurrent W eval books)
    (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (keep : Persists W eval)
    (safe : IsLogicalInductorStream W (payoff eval books) Set.univ Z) :
    ∃ P, IsLogicalInductorStream W eval Set.univ P ∧
      Approaches W (payoff eval books) (read P books) Z := by
  obtain ⟨m, D, one, persist⟩ := keep
  obtain ⟨n, K, k, deep⟩ := depth_of_li safe
  have nn := zero_le_one.trans k
  have okZ (i) (hi : n ≤ i) : Respects (W.atDay i) (payoff eval books) (Z i) :=
    (deep i hi).respects nn (Within.refl _ _ _ (by positivity))
  obtain ⟨C, sub, ok, tc⟩ := (coherent_hedged live okZ).decide
  have h := (variation_of_li safe).follows live (ok.pull books) (restrict_hedged sub)
  have cover : Covers W eval m (D*(K+1)) C := fun t => sub
    (span.eventuallySpans.covers (fun i _ => cap i) persist
      (zero_lt_one.trans_le one) deep nn t)
  have bound : 1 ≤ D*(K+1) := one_le_mul_of_one_le_of_one_le one (by linarith)
  have approx := span.approximable live ok (m := m)
    (fun i hi => cover.valid ok (zero_lt_one.trans_le bound) hi (live i)) h
  have attainable : Attainable W eval C := ⟨ok, tc, m, _, bound, cover, approx⟩
  exact lift_of_followed live cap attainable h

theorem Recurrent.exists_iff (span : Recurrent W eval books)
    (live : ∀ n, (W.atDay n).Nonempty) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧ Persists W eval ∧
      ∃ Z, IsLogicalInductorStream W (payoff eval books) Set.univ Z := by
  refine ⟨fun ⟨P, safe⟩ => ⟨(unrestricted_iff.mp safe).1,
    persists_of_safe safe, _, safe_read safe books⟩, ?_⟩
  rintro ⟨cap, keep, Z, safe⟩
  obtain ⟨P, h, _⟩ := span.lift live cap keep safe
  exact ⟨P, h⟩

theorem EventuallySpans.consensus (span : EventuallySpans W eval books)
    (live : ∀ n, (W.atDay n).Nonempty) (all : Consensus W (payoff eval books)) :
    Consensus W eval := fun _ _ p q => (span.approaches_iff live p q).mpr
      (all _ _ (safe_read p books) (safe_read q books))

/-- Agreement on the reduced and original problems is equivalent once
the two independent evidence conditions are satisfied. -/
theorem Recurrent.consensus_iff (span : Recurrent W eval books)
    (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (keep : Persists W eval) :
    Consensus W eval ↔ Consensus W (payoff eval books) := by
  refine ⟨?_, span.eventuallySpans.consensus live⟩
  intro all Y Z safeY safeZ
  obtain ⟨P, p, hy⟩ := span.lift live cap keep safeY
  obtain ⟨Q, q, hz⟩ := span.lift live cap keep safeZ
  exact hy.symm.trans ((approaches_read (all _ _ p q) books).trans hz)

end Dictionary
end Rati.LogicalInduction.Universal
