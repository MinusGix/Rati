/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalApproximation
import Rati.LogicalInduction.UniversalMarks

/-!
# Approximation from a dictionary of portfolios

Only portfolios of finite payoff spread are tested by `Tracks`. Suppose
each of these has the same payoff as cash plus a finite combination of
dictionary entries. Pricing the dictionary then suffices, even if the
full claim language is uncountable and the entries themselves are
unbounded. Every relation between representations has zero spread, so
approximation prices that relation exactly. Extend the resulting linear
price from representable portfolios to the entire claim space.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {s : Set World} {eval : World → Φ → R} {books : ι → Portfolio Φ R}
  {C : QuoteCone Φ R} {p : Φ → R} {z : ι → R} {ε a b d : R}
  {q r : Portfolio Φ R} {u v : Portfolio ι R}

/-- A dictionary spans the bounded portfolios modulo cash. Neither
boundedness of all claims nor independence of the entries is required. -/
def Spans (s : Set World) (eval : World → Φ → R) (books : ι → Portfolio Φ R) : Prop :=
  ∀ (q : Portfolio Φ R) (d : R), 0 ≤ d → Spread s eval q d →
    ∃ (u : Portfolio ι R) (b : R), ∀ w ∈ s,
      value (eval w) q = b + value (fun j => value (eval w) (books j)) u

omit [IsStrictOrderedRing R] in
theorem spans_singletons (s : Set World) (eval : World → Φ → R) :
    Spans s eval (fun x => Finsupp.single x 1) := by
  refine fun q _ _ _ => ⟨q, 0, fun w _ => ?_⟩
  simp

/-- Zero spread makes a constant portfolio immune to approximation error. -/
theorem Tracks.constant (track : Tracks C s eval ε p) (valid : Valid C s eval)
    (fixed : ∀ w ∈ s, value (eval w) q = b) : value p q = b := by
  have width : Spread s eval q 0 := by
    intro w hw v hv
    rw [fixed w hw, fixed v hv, sub_self]
  have low := track q b (valid q b fun w hw => (fixed w hw).ge) 0 le_rfl width
  have high := track (-q) (-b) (valid (-q) (-b) fun w hw => by
    rw [value_neg, fixed w hw]) 0 le_rfl width.neg
  exact le_antisymm (by simpa using high) (by simpa using low)

namespace Dictionary

/-- The payoff of one dictionary entry, used as a new claim. -/
def payoff (eval : World → Φ → R) (books : ι → Portfolio Φ R) (w : World) (j : ι) : R :=
  value (eval w) (books j)

/-- A demand on the dictionary is a demand on its combined holdings. -/
def pull (C : QuoteCone Φ R) (books : ι → Portfolio Φ R) : QuoteCone ι R :=
  {x | (Finsupp.linearCombination R books x.1, x.2) ∈ C}

section Algebra
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem value_combination (p : Φ → R) (books : ι → Portfolio Φ R) (u : Portfolio ι R) :
    value p (Finsupp.linearCombination R books u) = value (fun j => value p (books j)) u := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, value_finset_sum]
  simp only [value_smul]
  rfl

/-- A portfolio is represented by a dictionary portfolio and a cash adjustment. -/
def Rep (s : Set World) (eval : World → Φ → R) (books : ι → Portfolio Φ R)
    (q : Portfolio Φ R) (u : Portfolio ι R) (b : R) : Prop :=
  ∀ w ∈ s, value (eval w) q = b + value (payoff eval books w) u

private theorem Rep.add (h : Rep s eval books q u a) (k : Rep s eval books r v b) :
    Rep s eval books (q + r) (u + v) (a + b) := by
  intro w hw
  rw [value_add, value_add, h w hw, k w hw, add_add_add_comm]

private theorem Rep.smul (h : Rep s eval books q u a) (c : R) :
    Rep s eval books (c • q) (c • u) (c * a) := by
  intro w hw
  rw [value_smul, value_smul, h w hw, mul_add]

private def representable (s : Set World) (eval : World → Φ → R) (books : ι → Portfolio Φ R) :
    Submodule R (Portfolio Φ R) where
  carrier := {q | ∃ u a, Rep s eval books q u a}
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, a, h⟩ ⟨v, b, k⟩
    exact ⟨_, _, h.add k⟩
  smul_mem' := by
    rintro c _ ⟨u, a, h⟩
    exact ⟨_, _, h.smul c⟩

/-- Extend a dictionary price respecting constant payoffs. On every
representable portfolio the extension is uniquely prescribed. -/
theorem extend_price (fixed : ∀ u a, (∀ w ∈ s, value (payoff eval books w) u = a) →
    value z u = a) :
    ∃ p : Φ → R, ∀ q u a, Rep s eval books q u a → value p q = a + value z u := by
  let V := representable s eval books
  have haveRep (q : V) : ∃ u a, Rep s eval books q.val u a := q.property
  choose holdings cash fit using haveRep
  let f (q : V) := cash q + value z (holdings q)
  have price (q : V) (u a) (same : Rep s eval books q.val u a) : f q = a + value z u := by
    have diff := fixed (holdings q + -u) (a - cash q) (by
      intro w hw
      rw [value_add, value_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm _ (cash q)]
      exact (fit q w hw).symm.trans (same w hw))
    rw [value_add, value_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add,
      add_comm _ (cash q)] at diff
    exact diff
  let F : V →ₗ[R] R :=
    { toFun := f
      map_add' := by
        intro x y
        rw [price (x + y) _ _ ((fit x).add (fit y)), value_add]
        exact add_add_add_comm ..
      map_smul' := by
        intro c x
        rw [price (c • x) _ _ ((fit x).smul c), value_smul]
        exact (mul_add c _ _).symm }
  obtain ⟨g, hg⟩ := F.exists_extend
  refine ⟨fun x => g (Finsupp.single x 1), fun q u a same => ?_⟩
  let v : V := ⟨q, u, a, same⟩
  rw [value_linear]
  exact (show g q = f v from DFunLike.congr_fun hg v).trans (price v u a same)

end Algebra

omit [IsStrictOrderedRing R] in
theorem Rep.spread (same : Rep s eval books q u a) (width : Spread s eval q d) :
    Spread s (payoff eval books) u d := by
  intro w hw v hv
  have lim := width w hw v hv
  rwa [same _ hw, same _ hv, add_sub_add_left_eq_sub] at lim

end Dictionary

open Dictionary

omit [IsStrictOrderedRing R] in
/-- An affine representation of every individual claim is sufficient,
although the spanning hypothesis only asks for bounded portfolios. -/
theorem Spans.of_claims (each : ∀ x : Φ, ∃ (u : Portfolio ι R) (b : R), ∀ w ∈ s,
    eval w x = b + value (payoff eval books w) u) : Spans s eval books := by
  let V := representable s eval books
  have unit (x : Φ) : Finsupp.single x 1 ∈ V := by
    obtain ⟨u, b, match'⟩ := each x
    refine ⟨u, b, fun w hw => ?_⟩
    rw [value_single, one_mul, match' w hw]
  intro q _ _ _
  change q ∈ V
  rw [← Finsupp.sum_single q]
  refine V.sum_mem fun x _ => ?_
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using V.smul_mem (q x) (unit x)

omit [IsStrictOrderedRing R] in
/-- A second dictionary can describe the first. The intermediate
portfolio has the same spread as the one we started with. -/
theorem Spans.comp {κ : Type*} {more : κ → Portfolio ι R} (span : Spans s eval books)
    (next : Spans s (payoff eval books) more) :
    Spans s eval (fun k => Finsupp.linearCombination R books (more k)) := by
  intro q d hd width
  obtain ⟨u, a, first⟩ := span q d hd width
  change Rep s eval books q u a at first
  obtain ⟨v, b, second⟩ := next u d hd (first.spread width)
  refine ⟨v, a + b, fun w hw => ?_⟩
  rw [first _ hw, second _ hw, add_assoc]
  simp only [value_combination]
  rfl

omit [IsStrictOrderedRing R] in
theorem Coherent.pull (ok : Coherent C) (books : ι → Portfolio Φ R) :
    Coherent (Dictionary.pull C books) where
  cash b := by
    change (Finsupp.linearCombination R books 0, b) ∈ C ↔ _
    rw [map_zero, ok.cash]
  add := by
    intro u v a b hu hv
    change (Finsupp.linearCombination R books (u + v), a + b) ∈ C
    rw [map_add]
    exact ok.add hu hv
  scale := by
    intro u a hu c nn
    change (Finsupp.linearCombination R books (c • u), c * a) ∈ C
    rw [map_smul]
    exact ok.scale hu c nn

omit [IsStrictOrderedRing R] in
theorem Valid.pull (valid : Valid C s eval) (books : ι → Portfolio Φ R) :
    Valid (Dictionary.pull C books) s (payoff eval books) := by
  intro u b low
  change (Finsupp.linearCombination R books u, b) ∈ C
  apply valid
  intro w hw
  rw [value_combination]
  exact low w hw

omit [IsStrictOrderedRing R] in
theorem Tracks.pull (track : Tracks C s eval ε p) (books : ι → Portfolio Φ R) :
    Tracks (Dictionary.pull C books) s (payoff eval books) ε (fun j => value p (books j)) := by
  intro u b mem d hd width
  rw [← value_combination]
  apply track _ _ mem d hd
  intro w hw v hv
  rw [value_combination, value_combination]
  exact width w hw v hv

/-- Pricing the dictionary at a given tolerance is equivalent to pricing
the entire language at that same tolerance while preserving every quoted
dictionary entry, even the unbounded ones. -/
theorem Spans.tracks_iff (span : Spans s eval books) (ok : Coherent C)
    (valid : Valid C s eval) :
    Tracks (pull C books) s (payoff eval books) ε z ↔
      ∃ p, Tracks C s eval ε p ∧ ∀ j, value p (books j) = z j := by
  constructor
  · intro track
    obtain ⟨p, eq⟩ := extend_price (s := s) (eval := eval) (books := books) (z := z)
      (fun _ _ fixed => track.constant (valid.pull books) fixed)
    refine ⟨p, fun q b mem d hd width => ?_, fun j => ?_⟩
    · obtain ⟨u, a, same⟩ := span q d hd width
      change Rep s eval books q u a at same
      let y := Finsupp.linearCombination R books u
      have hedge : (y + -q, -a) ∈ C := by
        apply valid
        intro w hw
        rw [value_add, value_neg, same w hw]
        have : value (eval w) y = value (payoff eval books w) u := value_combination ..
        rw [this]
        linarith
      have demand := ok.add hedge mem
      rw [add_assoc, neg_add_cancel, add_zero] at demand
      have bound := track u _ demand d hd (same.spread width)
      rw [eq _ _ _ same]
      linarith
    have same : Rep s eval books (books j) (Finsupp.single j 1) 0 :=
      fun w _ => by simp [payoff]
    simpa using eq _ _ _ same
  rintro ⟨p, track, eq⟩
  rw [← funext eq]
  exact track.pull books

/-- Countability of a spanning dictionary replaces countability of
the claim language. The only countable construction is on the books. -/
theorem Coherent.tracks_of_dictionary [Archimedean R] [Countable ι] (ok : Coherent C)
    (valid : Valid C s eval) (live : s.Nonempty) (span : Spans s eval books) (pos : 0 < ε) :
    ∃ p, Tracks C s eval ε p := by
  obtain ⟨_, track⟩ := (ok.pull books).tracks (valid.pull books) live pos
  obtain ⟨p, full, _⟩ := (span.tracks_iff ok valid).mp track
  exact ⟨p, full⟩

end Rati.LogicalInduction.Universal
