/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDictionaryCapital
import Rati.LogicalInduction.UniversalCoordinates

/-!
# Which prices need to be observed?

A fixed dictionary is enough to *identify* the predictions of a safe
market as soon as each bounded position separately becomes representable.
There need not be a single date on which the dictionary spans all of them.
A stronger, simultaneous hypothesis will be used for *extension*.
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

/-- Quotes of the book portfolios, in the order given by the dictionary. -/
def read (P : Market Φ R) (books : ι → Portfolio Φ R) : Market ι R :=
  fun i j => value (P i) (books j)

section
omit [LinearOrder R] [IsStrictOrderedRing R]

/-- Trading the portfolios themselves reproduces the entire profit path. -/
theorem profit (P : Market Φ R) (books : ι → Portfolio Φ R)
    (T : Trader ι R) (w : World) (n : ℕ) :
    worldProfit P eval (expand books T) w n =
      worldProfit (read P books) (payoff eval books) T w n :=
  profit_expand (m := 0) (fun _ _ _ => rfl) (by simp) w n

end

omit [IsStrictOrderedRing R] in
theorem safe_read (safe : IsLogicalInductorStream W eval Set.univ P)
    (books : ι → Portfolio Φ R) :
    IsLogicalInductorStream W (payoff eval books) Set.univ (read P books) := by
  intro T _ exploit
  apply safe (expand books T) trivial
  simpa only [ExploitsStream, BoundedBelowStream, UnboundedAboveStream, profit] using exploit

omit [IsStrictOrderedRing R] in
theorem approaches_read (near : Approaches W eval P Q) (books : ι → Portfolio Φ R) :
    Approaches W (payoff eval books) (read P books) (read Q books) := by
  intro ε pos
  obtain ⟨m, h⟩ := near ε pos
  refine ⟨m, fun i hi u d nn width => ?_⟩
  unfold read
  rw [← value_combination, ← value_combination]
  apply h i hi _ d nn
  intro w hw v hv
  rw [value_combination, value_combination]
  exact width w hw v hv

/-- Each bounded portfolio may have its own date of representation. -/
def EventuallySpans (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) : Prop :=
  ∀ i q d, 0 ≤ d → Spread (W.atDay i) eval q d →
    ∃ n ≥ i, ∃ u a, Rep (W.atDay n) eval books q u a

/-- One fixed dictionary spans at arbitrarily late dates. -/
def Recurrent (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) : Prop :=
  ∀ k, ∃ n ≥ k, Spans (W.atDay n) eval books

omit [IsStrictOrderedRing R] in
theorem Recurrent.eventuallySpans (rep : Recurrent W eval books) :
    EventuallySpans W eval books := by
  intro i q d nn width
  obtain ⟨n, late, span⟩ := rep i
  exact ⟨n, late, span _ _ nn (width.mono (W.anti late))⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Rep.later (h : Rep (W.atDay i) eval books q u a) (le : i ≤ n) :
    Rep (W.atDay n) eval books q u a :=
  fun w hw => h w (W.anti le hw)

/-- Every feasible price respects every affine representation. -/
theorem Rep.priced (h : Rep s eval books q u a) (ok : Respects s eval p)
    (live : s.Nonempty) :
    value p q = a + value (fun j => value p (books j)) u := by
  let r := q + -(Finsupp.linearCombination R books u)
  have eq (w) (hw : w ∈ s) : value (eval w) r = a := by
    unfold r
    rw [value_add, value_neg, value_combination, h _ hw]
    exact add_neg_cancel_right _ _
  have low := ok r a (fun w hw => (eq w hw).ge) live
  have high := ok (-r) (-a) (fun w hw => by rw [value_neg, eq w hw]) live
  rw [value_neg, neg_le_neg_iff] at high
  have e := le_antisymm high low
  unfold r at e
  rw [value_add, value_neg, value_combination, ← sub_eq_add_neg] at e
  exact sub_eq_iff_eq_add.mp e

/-- No coordinated maturity or simultaneous spanning is necessary to
tell apart the long-run forecasts of two safe markets. -/
theorem EventuallySpans.approaches_iff [Archimedean R] (span : EventuallySpans W eval books)
    (live : ∀ n, (W.atDay n).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) :
    Approaches W eval P Q ↔
      Approaches W (payoff eval books) (read P books) (read Q books) := by
  refine ⟨fun h => approaches_read h books, fun near =>
    (Universal.approaches_iff live psafe qsafe).mpr ?_⟩
  obtain ⟨j, _, hP, dp⟩ := depth_of_li psafe
  obtain ⟨k, _, hQ, dq⟩ := depth_of_li qsafe
  intro i q width ε pos
  obtain ⟨n, late, u, a, rep⟩ := span i q 1 zero_le_one width
  obtain ⟨m, good⟩ := near ε pos
  let t := n + m + j + k
  have nt : n ≤ t := by unfold t; omega
  have ht := rep.later nt
  have dp' := (dp t (by unfold t; omega)).respects (zero_le_one.trans hP)
    (Within.refl _ _ _ (by positivity))
  have dq' := (dq t (by unfold t; omega)).respects (zero_le_one.trans hQ)
    (Within.refl _ _ _ (by positivity))
  refine ⟨t, late.trans nt, ?_⟩
  rw [ht.priced dp' (live t), ht.priced dq' (live t), add_sub_add_left_eq_sub]
  have small := good t (by unfold t; omega) u 1 zero_le_one
    (ht.spread (width.mono (W.anti (late.trans nt))))
  rw [mul_one] at small
  exact small

end Dictionary
end Rati.LogicalInduction.Universal
