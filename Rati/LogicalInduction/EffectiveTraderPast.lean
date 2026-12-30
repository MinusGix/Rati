/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderPastSigned
import Rati.LogicalInduction.EffectiveTraderExistence

/-!
# Past-dependent forecasts of an unresolved bit

A forecaster can use every quote on every earlier date. It can select
its next position discontinuously. Its signed orders are fixed before
today's quotes are chosen. For any countable family, a single market
protects against the entire rational span together with every computable
schedule and the witnesses for the core logical induction properties.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal

open OpenFrontier

/-- No regularity or computability is imposed on the use of yesterday's history. -/
abbrev Forecaster := (n : ℕ) → (Fin n → ℕ → ℚ) → ℚ

def realized (a : Forecaster) (P : Market ℕ ℚ) (n : ℕ) : ℚ :=
  a n (fun i => P i.val)

def pastPolicy (a : Forecaster) : Adaptive.Policy ℕ where
  day n h := ⟨[(n, .const (a n h))]⟩
  causal n _ := Nat.zero_le n

theorem pastPolicy_eq (a : Forecaster) (P : Market ℕ ℚ) :
    (pastPolicy a).toTrader P = orders (realized a P) := by
  funext n
  simp [pastPolicy, Adaptive.Policy.toTrader, DayStrategy.toPortfolio, ExpressibleFeature.eval,
    realized, orders]

noncomputable def pastTraders (A : Set Forecaster) (P : Market ℕ ℚ) : Set (Trader ℕ ℚ) :=
  (fun a => orders (realized a P)) '' A

/-- Every nonnegative realized stake whose discounted payments have bounded
total is itself bounded. The bound can depend on both market and forecaster. -/
def BoundedStakes (A : Set Forecaster) (P : Market ℕ ℚ) : Prop :=
  ∀ a ∈ A, (∀ n, 0 ≤ realized a P n) →
    FiniteCost (fun n => realized a P n * discount P n) →
      ∃ B : ℚ, ∀ n, realized a P n ≤ B

variable {P : Market ℕ ℚ} {A : Set Forecaster}

/-- Exact signed criterion for any family containing the unit buyer
and closed under taking the gap below a constant. -/
theorem past_safe_iff (nn : ∀ n, 0 ≤ discount P n) (one : 1 ∈ A)
    (gap : ∀ a ∈ A, ∀ M : ℚ, (fun n h => M - a n h) ∈ A) :
    IsLogicalInductorStream bits bitPayoff (pastTraders A P) P ↔
      FiniteCost (discount P) ∧ BoundedStakes A P := by
  constructor
  · intro safe
    have cost := finite_of_one nn (safe _ ⟨1, one, rfl⟩)
    refine ⟨cost, fun a ha pos paid => ?_⟩
    by_contra unbounded
    apply safe _ ⟨_, gap a ha 0, rfl⟩
    apply (exploits_iff_gap cost).mpr
    refine ⟨0, le_rfl, ?_⟩
    simpa only [realized, sub_sub_cancel] using And.intro pos (And.intro paid unbounded)
  rintro ⟨cost, bounded⟩ _ ⟨a, ha, rfl⟩ exploit
  obtain ⟨M, _, pos, paid, unbounded⟩ := (exploits_iff_gap cost).mp exploit
  exact unbounded (bounded _ (gap a ha M) pos paid)

/-- Protect all finite rational linear combinations of forecasts and constants. -/
def positions (A : Set Forecaster) : Submodule ℚ Forecaster :=
  Submodule.span ℚ (insert 1 A)

theorem positions_countable (family : A.Countable) : (positions A : Set Forecaster).Countable := by
  let X := insert (1 : Forecaster) A
  let : Countable X := (family.insert 1).to_subtype
  let terms (xs : List (ℚ × X)) := (xs.map fun c => c.1 • c.2.val).sum
  refine (Set.countable_range terms).mono ?_
  intro x hx
  change x ∈ Submodule.span ℚ X at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨[(1, ⟨x, hx⟩)], by simp [terms]⟩
  | zero => exact ⟨[], rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨xs, rfl⟩ := hx
    obtain ⟨ys, rfl⟩ := hy
    exact ⟨xs ++ ys, by simp [terms]⟩
  | smul r x mem hx =>
    clear mem
    obtain ⟨xs, rfl⟩ := hx
    refine ⟨xs.map (fun c => (r * c.1, c.2)), ?_⟩
    induction xs with
    | nil => simp [terms]
    | cons c xs ih =>
      simp only [terms, List.map_cons, List.sum_cons, smul_add, mul_smul] at ih ⊢
      rw [ih]

/-- The complete logical induction construction can simultaneously
include the signed orders from a countable family of past forecasters. -/
theorem past_span_exists (family : A.Countable) :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      IsLogicalInductorStream bits bitPayoff (pastTraders (positions A) P) P ∧
      FiniteCost (discount P) ∧ BoundedStakes (positions A) P := by
  have live : bits.limit.Nonempty :=
    ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩
  have unit : ∀ w ∈ bits.atDay 0, ∀ x, 0 ≤ bitPayoff w x ∧ bitPayoff w x ≤ 1 := by
    intro w _ x
    unfold bitPayoff
    split <;> simp
  obtain ⟨P, core, safe, active⟩ :=
    complete_exists unit live ((positions_countable family).image pastPolicy)
  have protect : IsLogicalInductorStream bits bitPayoff (pastTraders (positions A) P) P := by
    rintro _ ⟨a, ha, rfl⟩
    exact active _ ⟨_, ⟨a, ha, rfl⟩, pastPolicy_eq a P⟩
  have one : (1 : Forecaster) ∈ positions A :=
    Submodule.subset_span (Set.mem_insert _ _)
  have gap (a) (ha : a ∈ positions A) (M : ℚ) : (fun n h => M - a n h) ∈ positions A := by
    have constant : (fun _ _ => M) ∈ positions A := by
      simpa only [show M • (1 : Forecaster) = (fun _ _ => M) by
        funext n h
        exact mul_one M] using (positions A).smul_mem M one
    exact (positions A).sub_mem constant ha
  exact ⟨P, core, safe, protect,
    (past_safe_iff (fun n => sub_nonneg.mpr (core.unit n n).2) one gap).mp protect⟩

/-- No designated forecaster can finance an unbounded nonnegative stake
at bounded total cost, even using every past price vector. -/
theorem past_exists (family : A.Countable) :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      FiniteCost (discount P) ∧ ∀ a ∈ A, (∀ n, 0 ≤ realized a P n) →
        (¬ ∃ B : ℚ, ∀ n, realized a P n ≤ B) →
        ¬ FiniteCost (fun n => realized a P n * discount P n) := by
  obtain ⟨P, core, safe, _, cost, bound⟩ := past_span_exists family
  refine ⟨P, core, safe, cost, fun a ha pos unbounded paid => ?_⟩
  exact unbounded (bound a (Submodule.subset_span (Set.mem_insert_of_mem _ ha)) pos paid)

end Rati.LogicalInduction.Universal.Effective.Diagonal
