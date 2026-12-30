/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderCompile

/-!
# One market protected against a countable family of readers

The payoff system can have graded truth values and arbitrary sets of
claims and worlds. A reference vector need only respect each day's
certified floors and price the observed claims at one. It does not have
to arise from a single surviving world.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

noncomputable def family (test : ι → ℚ → Bool) (claim : ℕ → Φ)
    (C : Set (Reader ι Φ)) (P : Market Φ ℚ) : Set (Trader Φ ℚ) :=
  (fun r : Reader ι Φ => r.trade test claim P) '' C

/-- Any countable family can be registered before the market is chosen. -/
def Protects (W : WorldStream World) (eval : World → Φ → ℚ)
    (test : ι → ℚ → Bool) (claim : ℕ → Φ) : Prop :=
  ∀ C : Set (Reader ι Φ), C.Countable → ∃ P : Market Φ ℚ, UnitPrices P ∧
    IsLogicalInductorStream W eval (family test claim C P) P

theorem Engine.exists_market (e : Engine ι Φ)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval e.ref) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧
      IsLogicalInductorStream W eval (family e.test e.claim (Set.range e.readers) P) P := by
  obtain ⟨P, prices, safe⟩ := AdaptiveGraded.exists_market e.policy unit
  refine ⟨e.view.output P, e.output_unit prices, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact transfer_tail e.pos e.le ref (safe _ ⟨i, rfl⟩) unit
    ⟨i, fun n le w hw => e.error prices le (unit w (W.anti (Nat.zero_le n) hw))⟩

theorem Room.exists_market (room : Room test)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval p) (bound : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (top : ∀ n, p (claim n) = 1)
    {C : Set (Reader ι Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧
      IsLogicalInductorStream W eval (family test claim C P) P := by
  obtain ⟨c, pos, le, rich⟩ := room
  let zero : Reader ι Φ := ofPolicy ι (fixedPolicy 0)
  let e : Engine ι Φ :=
    ⟨test, claim, Set.enumerateCountable count zero, p, bound, top, c, pos, le, rich⟩
  obtain ⟨P, prices, safe⟩ := e.exists_market unit ref
  have cover : C ⊆ Set.range e.readers := Set.subset_range_enumerate count zero
  exact ⟨P, prices, fun T h => safe T (Set.image_mono cover h)⟩

theorem Room.at_limit (room : Room test)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {v : World} (live : v ∈ W.limit) (top : ∀ n, eval v (claim n) = 1)
    {C : Set (Reader ι Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧
      IsLogicalInductorStream W eval (family test claim C P) P :=
  room.exists_market unit (fun n _ _ lo _ => lo v (Set.mem_iInter.mp live n))
    (unit v (Set.mem_iInter.mp live 0)) top count

/-- Include any countable class of trading schedules alongside the
readers. An ordinary adaptive policy is a reader with no questions. -/
theorem Protects.with_fixed (can : Protects W eval test claim)
    {A : Set (Trader Φ ℚ)} (fixed : A.Countable)
    {C : Set (Reader ι Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧ IsLogicalInductorStream W eval A P ∧
      IsLogicalInductorStream W eval (family test claim C P) P := by
  have group := (fixed.image (fun T => ofPolicy ι (fixedPolicy T))).union count
  obtain ⟨P, prices, safe⟩ := can _ group
  refine ⟨P, prices, fun T mem => safe T ⟨_, .inl ⟨T, mem, rfl⟩, by simp⟩, ?_⟩
  rintro _ ⟨r, mem, rfl⟩
  exact safe _ ⟨r, .inr mem, rfl⟩

theorem Protects.complete [Countable Φ] (can : Protects W eval test claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty)
    {A : Set (Trader Φ ℚ)} (fixed : A.Countable)
    {C : Set (Reader ι Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, Complete.SatisfiesCompleteLIA W eval P ∧
      IsLogicalInductorStream W eval A P ∧
      IsLogicalInductorStream W eval (family test claim C P) P := by
  obtain ⟨e, cover⟩ := (Complete.completeEfficiencyClass (Φ := Φ)).countable_cover
  let a := fun k => ofPolicy ι (Adaptive.Policy.ofStrategy (e k))
  have all := (Set.countable_range a).union count
  obtain ⟨P, prices, safe, extra⟩ := can.with_fixed fixed all
  refine ⟨P, Complete.satisfiesCompleteLIA_of_isLI live unit prices ?_, safe, ?_⟩
  · rintro _ ⟨s, mem, rfl⟩
    obtain ⟨k, rfl⟩ := cover _ mem
    exact extra _ ⟨a k, .inl ⟨k, rfl⟩, rfl⟩
  rintro _ ⟨r, mem, rfl⟩
  exact extra _ ⟨r, .inr mem, rfl⟩

end Rati.LogicalInduction.Universal.Effective.Reader
