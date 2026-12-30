/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTrader
import Rati.LogicalInduction.AdaptiveGraded
import Rati.LogicalInduction.OpenFrontier
import Rati.LogicalInduction.EffectiveTraderExistenceCodes

/-!
# One market for every computable schedule and countably many adaptive policies

Encode each fixed schedule by a policy that issues its orders as constant
expressions. Include these policies together with any countable family
of adaptive traders in the graded logical induction construction.

Total programs form a countable family. The enumeration used in this proof
need not be computable. The same caveat applies to the market itself.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Adaptive
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- A computable schedule is determined by one program producing its order lists. -/
theorem schedules_countable (Φ : Type*) [Primcodable Φ] : (schedules Φ).Countable := by
  refine ((computable_countable ℕ (Order Φ)).image (fun f n => shares (f n))).mono ?_
  rintro T ⟨o, comp, same⟩
  exact ⟨o, comp, funext same⟩

private def orders (o : Order Φ) : DayStrategy Φ ℚ :=
  ⟨o.map fun x => (x.1, ExpressibleFeature.const x.2)⟩

private theorem rank_zero (o : Order Φ) : (orders o).rank = 0 := by
  induction o with
  | nil => rfl
  | cons u o ih =>
    change max (ExpressibleFeature.const (Φ := Φ) u.2).rank (orders o).rank = 0
    rw [ih]
    rfl

private theorem execute (o : Order Φ) (P : Market Φ ℚ) :
    (orders o).toPortfolio P = shares o := by
  induction o with
  | nil => rfl
  | cons u o ih =>
    rw [shares_cons, ← ih]
    rfl

/-- Execute a fixed trader by ignoring all past and present prices. -/
noncomputable def fixedPolicy (T : Trader Φ ℚ) : Policy Φ where
  day n _ := orders (shares_surjective (T n)).choose
  causal n _ := (rank_zero _).le.trans (Nat.zero_le n)

@[simp] theorem fixedPolicy_eq (T : Trader Φ ℚ) (P : Market Φ ℚ) :
    (fixedPolicy T).toTrader P = T := by
  funext n
  exact (execute _ P).trans (shares_surjective (T n)).choose_spec

/-- Arbitrary countable sets of fixed traders and adaptive policies can
be protected simultaneously. Neither claims nor worlds need codes. -/
theorem countable_exists {A : Set (Trader Φ ℚ)} {C : Set (Policy Φ)}
    (unit : ∀ w ∈ W.atDay 0, ∀ x, 0 ≤ eval w x ∧ eval w x ≤ 1)
    (traders : A.Countable) (policies : C.Countable) :
    ∃ P : Market Φ ℚ, (∀ n j, 0 ≤ P n j ∧ P n j ≤ 1) ∧
      IsLogicalInductorStream W eval A P ∧
      IsLogicalInductorStream W eval ((fun c : Policy Φ => c.toTrader P) '' C) P := by
  have family := (traders.image fixedPolicy).union policies
  let enum := Set.enumerateCountable family (fixedPolicy 0)
  have cover : fixedPolicy '' A ∪ C ⊆ Set.range enum := Set.subset_range_enumerate family _
  obtain ⟨P, hp, li⟩ := AdaptiveGraded.exists_market enum unit
  refine ⟨P, hp, ?_, ?_⟩
  · intro T hT
    obtain ⟨k, eq⟩ := cover (.inl ⟨T, hT, rfl⟩)
    exact li _ ⟨k, by simp only [eq, fixedPolicy_eq]⟩
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨k, eq⟩ := cover (.inr hc)
  exact li _ ⟨k, by simp only [eq]⟩

variable [Primcodable Φ]

/-- Computable schedules require only unit-bounded rational payoffs. -/
theorem bounded_exists (unit : ∀ w ∈ W.atDay 0, ∀ x, 0 ≤ eval w x ∧ eval w x ≤ 1) :
    ∃ P : Market Φ ℚ, (∀ n j, 0 ≤ P n j ∧ P n j ≤ 1) ∧
      IsLogicalInductorStream W eval (schedules Φ) P := by
  obtain ⟨P, hp, li, _⟩ := countable_exists unit (schedules_countable Φ) Set.countable_empty
  exact ⟨P, hp, li⟩

theorem boolean_exists (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    ∃ P : Market Φ ℚ, (∀ n j, 0 ≤ P n j ∧ P n j ≤ 1) ∧
      IsLogicalInductorStream W eval (schedules Φ) P := by
  apply bounded_exists
  intro w hw x
  rcases bits w hw x with eq | eq <;> simp [eq]

/-- Include the original witnesses for all ten core properties alongside
computable schedules and any additional countable family of policies. -/
theorem complete_exists {C : Set (Policy Φ)}
    (unit : ∀ w ∈ W.atDay 0, ∀ x, 0 ≤ eval w x ∧ eval w x ≤ 1)
    (live : W.limit.Nonempty) (policies : C.Countable) :
    ∃ P : Market Φ ℚ, Complete.SatisfiesCompleteLIA W eval P ∧
      IsLogicalInductorStream W eval (schedules Φ) P ∧
      IsLogicalInductorStream W eval ((fun c : Policy Φ => c.toTrader P) '' C) P := by
  obtain ⟨e, cover⟩ := (Complete.completeEfficiencyClass (Φ := Φ)).countable_cover
  have family := (Set.countable_range (fun k => Policy.ofStrategy (e k))).union policies
  obtain ⟨P, hp, li, extra⟩ := countable_exists unit (schedules_countable Φ) family
  refine ⟨P, Complete.satisfiesCompleteLIA_of_isLI live unit hp ?_, li, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨k, rfl⟩ := cover s hs
    exact extra _ ⟨_, .inl ⟨k, rfl⟩, rfl⟩
  rintro _ ⟨c, hc, rfl⟩
  exact extra _ ⟨c, .inr hc, rfl⟩

open OpenFrontier

theorem bits_exists :
    ∃ P : Market ℕ ℚ, (∀ n j, 0 ≤ P n j ∧ P n j ≤ 1) ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P := by
  apply boolean_exists
  intro w _ x
  unfold bitPayoff
  split <;> simp

/-- Even on a stream with a unique surviving world, all the core
properties and safety against computable schedules are compatible with
exploitation by unrestricted traders. -/
theorem bits_complete :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      ¬ IsLogicalInductorStream bits bitPayoff Set.univ P := by
  have live : bits.limit.Nonempty :=
    ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩
  have unit : ∀ w ∈ bits.atDay 0, ∀ x, 0 ≤ bitPayoff w x ∧ bitPayoff w x ≤ 1 := by
    intro w _ x
    unfold bitPayoff
    split <;> simp
  obtain ⟨P, core, li, _⟩ := complete_exists unit live Set.countable_empty
  exact ⟨P, core, li, bits_impossible P⟩

end Rati.LogicalInduction.Universal.Effective
