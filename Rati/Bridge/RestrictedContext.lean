/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ContextMarket
import Rati.Bridge.RestrictedContextMarket

/-!
# Which records support logical induction under restricted evidence?

For every admissible stream one record must suffice for pricing all later
queries. A necessary and sufficient condition on a finite space of hypotheses
is simultaneous balancing of every merged pair, in every context, by one
strictly positive weighting on each terminal support. The weighting can
vary across supports. Pairwise tests with independently chosen weights do
not suffice.

The claim type `X × Z` separates stored inputs from future queries. Both
types can be infinite. Taking `Z = List A` recovers expression contexts.
-/

namespace Rati.Bridge.RestrictedContext

open Finset Rati.LogicalInduction Rati.Math.Stiemke

variable {X Z M H : Type} (store : X → M)

/-- One equality demanded by the record. -/
structure Test (store : X → M) (Z : Type) where
  left : X
  right : X
  same : store left = store right
  query : Z

/-- Buy one claim and sell the other. -/
noncomputable def spread (t : Test store Z) : Equation (X × Z) where
  asset := Finsupp.single (t.left,t.query) 1 + Finsupp.single (t.right,t.query) (-1)
  target := 0

theorem spread_value (t : Test store Z) (p : X × Z → ℚ) :
    value p (spread store t).asset = p (t.left,t.query) - p (t.right,t.query) := by
  unfold value
  simp only [spread]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
  simp [sub_eq_add_neg]

/-- Two inputs with the same record receive the same quote for each query. -/
def Reads (p : X × Z → ℚ) : Prop :=
  ∀ z, Function.FactorsThrough (fun x => p (x, z)) store

theorem fits_iff (p : X × Z → ℚ) :
    Fits (spread store) p ↔ Reads store p := by
  have e (t : Test store Z) :
      value p (spread store t).asset = (spread store t).target ↔
        p (t.left,t.query) = p (t.right,t.query) :=
    (spread_value store t p).symm ▸ sub_eq_zero
  exact ⟨fun h z x y same => (e ⟨x,y,same,z⟩).mp (h _), fun h t =>
    (e t).mpr (h t.query t.same)⟩

variable (v : H → X × Z → ℚ) (streams : Set (WorldStream H))

/-- The same record works for every allowed stream, with an arbitrary
choice of safe process on each. -/
def SupportsOn : Prop :=
  ∀ W ∈ streams, ∃ P, IsLogicalInductorStream W v Set.univ P ∧ ∀ n, Reads store (P n)

/-- A single rule for every evidence path. Only today's plausible set and
the record are available when pricing a query. -/
def Causal : Prop :=
  ∃ q : Set H → X × Z → ℚ, (∀ S, Reads store (q S)) ∧
    ∀ W ∈ streams, IsLogicalInductorStream W v Set.univ (fun n => q (W.atDay n))

variable [Finite H]

/-- Unnormalized expectations permit empty supports, which impose no test. -/
noncomputable def aggregate (S : Set H) (μ : H → ℚ) (q : X × Z) : ℚ :=
  ∑ w ∈ points S, μ w * v w q

/-- One positive weighting must work simultaneously for all declarations of
equivalence made by this record on the support `S`. -/
def Joint (S : Set H) : Prop :=
  ∃ μ : H → ℚ, (∀ w ∈ S, 0 < μ w) ∧ Reads store (aggregate v S μ)

omit [Finite H] in
theorem spread_gap (t : Test store Z) (w : H) :
    gap v (spread store) t w = v w (t.left,t.query) - v w (t.right,t.query) := by
  rw [gap, spread_value]
  exact sub_zero _

theorem joint_iff (S : Set H) :
    Joint store v S ↔
      ∃ μ, Balances (points S) (gap v (spread store)) μ := by
  have e (μ : H → ℚ) (t : Test store Z) :
      (∑ w ∈ points S, μ w * gap v (spread store) t w) =
        aggregate v S μ (t.left,t.query) - aggregate v S μ (t.right,t.query) := by
    simp only [spread_gap, aggregate, mul_sub, sum_sub_distrib]
  constructor
  · rintro ⟨μ,pos,h⟩
    exact ⟨μ,fun w hw => pos w (mem_points.mp hw), fun t => (e μ t).trans
      (sub_eq_zero.mpr (h t.query t.same))⟩
  rintro ⟨μ,pos,h⟩
  exact ⟨μ,fun w hw => pos w (mem_points.mpr hw), fun z x y same =>
    sub_eq_zero.mp ((e μ ⟨x,y,same,z⟩).symm.trans (h _))⟩

private theorem spreads_feasible :
    ∃ p : X × Z → ℚ, Fits (spread store) p :=
  ⟨fun _ => 0, (fits_iff _ _).mpr (fun _ _ _ _ => rfl)⟩

/-- The two quantifiers over a record and the possible continuations stay
inside one common posterior constraint for each terminal support. -/
theorem supports_iff :
    SupportsOn store v streams ↔ ∀ W ∈ streams, Joint store v W.limit := by
  have h (W : WorldStream H) : Admits v (spread store) W Set.univ ↔ Joint store v W.limit := by
    rw [admits_iff v _ W (fun _ => Set.mem_univ _), joint_iff,
      and_iff_right (spreads_feasible store)]
  simp only [SupportsOn, ← h, Admits, fits_iff]

/-- A common selector observing only the current evidence is sufficient
even if separate markets were originally permitted to know the future. -/
theorem causal_iff : Causal store v streams ↔ SupportsOn store v streams := by
  rw [supports_iff]
  have h := simultaneous_iff v (spread store) streams
  rw [and_iff_right (spreads_feasible store)] at h
  simpa only [Causal, fits_iff, ← joint_iff] using h

/-- A collection of *bounded-size* joint checks suffices. The bound is
on tested equalities per subsystem, not on the number of possible tests. -/
theorem checks_iff :
    SupportsOn store v streams ↔ ∀ W ∈ streams,
      ∀ s : Finset (Test store Z), s.card ≤ (points W.limit).card →
        ∃ μ : H → ℚ, (∀ w ∈ W.limit, 0 < μ w) ∧ ∀ t ∈ s,
          aggregate v W.limit μ (t.left,t.query) = aggregate v W.limit μ (t.right,t.query) := by
  simp only [supports_iff, joint_iff, Rati.Math.Stiemke.checks_iff, mem_points,
    spread_gap, mul_sub, sum_sub_distrib, sub_eq_zero, aggregate]

/-- The failure of the record is witnessed on one allowed stream. The
same fixed portfolio exploits every pricing rule respecting the record. -/
theorem obstruction (bad : ¬ SupportsOn store v streams) :
    ∃ W ∈ streams, ∃ s : Finset (Test store Z), s.card ≤ (points W.limit).card ∧
      ∃ c : Test store Z → ℚ, ∀ P : Market (X × Z) ℚ, (∀ n, Reads store (P n)) →
        ExploitsStream W v P (fun _ => combine (spread store) s c) := by
  rw [supports_iff] at bad
  push Not at bad
  obtain ⟨W,hW,no⟩ := bad
  rw [joint_iff] at no
  obtain ⟨s,hs,c,h⟩ := small_witness v (spread store) W no
  exact ⟨W,hW,s,hs,c,fun P fit => h P (fun n i _ => (fits_iff store _).mpr (fit n) i)⟩

/-- If every singleton is a possible endpoint, the old pointwise criterion
returns. The family need not include any constant streams. -/
theorem separates_iff (singletons : ∀ w, ∃ W ∈ streams, W.limit = {w}) :
    SupportsOn store v streams ↔
      ∀ z, Function.FactorsThrough (fun x w => v w (x,z)) store := by
  rw [supports_iff]
  constructor
  · intro h z x y hxy
    funext w
    obtain ⟨W,hW,hw⟩ := singletons w
    obtain ⟨μ,pos,fit⟩ := h W hW
    rw [hw] at pos fit
    have one : points ({w} : Set H) = {w} := by classical exact Finset.ext (by simp)
    exact mul_left_cancel₀ (pos w rfl).ne'
      (by simpa [aggregate, one] using fit z hxy)
  intro h W _
  exact ⟨fun _ => 1,fun _ _ => zero_lt_one, fun z _ _ hxy =>
    sum_congr rfl fun w _ => congrArg (fun t => 1 * t) (congrFun (h z hxy) w)⟩

end Rati.Bridge.RestrictedContext
