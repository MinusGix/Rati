/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadBound
import Rati.LogicalInduction.EffectiveSpreadHedge
import Rati.LogicalInduction.EffectiveSpreadPolicy

/-!
# The exact price of one leg and a signal about their difference

When the original claims have bounded simultaneous losses, revealing
one exact price in the enlarged market leaves the test for observing
the spread unchanged. The revealed leg may change on a fixed schedule.
Both legs can still pay zero or one forever.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Reader

variable {v : World}

theorem scaled (rich : Moving.Windows s) :
    Moving.Windows (Moving.scale s (fun _ => 1/8)) := by
  obtain ⟨c, pos, le, a, cost, dense⟩ := rich
  refine ⟨c, pos, le, _, cost.scale (by norm_num : (0 : ℚ) ≤ 8), fun n => ?_⟩
  obtain ⟨b, hit⟩ := dense n
  refine ⟨b, fun l u lo lt hi => ?_⟩
  obtain ⟨d, dl, du, eq⟩ := hit (l / 8) (u / 8)
    (by linarith) (by linarith) (by linarith)
  refine ⟨8 * d, by linarith, by linarith, ?_⟩
  simpa only [Moving.scale, ← mul_assoc, show (1 / 8 : ℚ) * 8 = 1 by norm_num, one_mul] using eq

def leg (pin : ℕ → Bool) (claim : ℕ → Φ) (n : ℕ) : Option Φ :=
  if pin n then some (claim n) else none

/-- Register all rational reserves before choosing the common market.
The true risk bound of a potential exploiter need not be known. -/
theorem register (cap : BoundedLoss W eval claim)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (s : ℕ → ℚ → σ) (pin : ℕ → Bool)
    {C : Set (Rule σ Φ)} (count : C.Countable) :
    ∃ D : Set (σ → Policy Φ), D.Countable ∧ ∀ P : Market Φ ℚ, UnitPrices P →
      IsLogicalInductorStream W eval
        ((fun r => Moving.execute (Moving.scale s (fun _ => 1/8)) claim r P) '' D) P →
      let Y := publish pin claim P
      IsLogicalInductorStream (worlds W) (pay eval)
        ((fun r => execute s pin claim r Y) '' C) Y := by
  let test : σ → Policy Φ := fun _ => fixedPolicy (buy claim)
  let build := fun p : Rule σ Φ × ℚ => policy eval v p.2 s pin claim p.1
  have cases := (count.prod (Set.countable_univ (α := ℚ))).image build
  refine ⟨_, cases.insert test, fun P prices safe => ?_⟩
  have guard : ¬ ExploitsStream W eval P (buy claim) := by
    apply safe
    refine ⟨test, .inl rfl, ?_⟩
    funext n
    simp [test, Moving.execute]
  have total := cap.finite live prices guard
  intro Y
  rintro _ ⟨r, hr, rfl⟩ ⟨⟨B, risk⟩, high⟩
  let b := max 1 B
  have solvent : Risk W eval Y (execute s pin claim r Y) b := fun n w hw =>
    (neg_le_neg (le_max_right ..)).trans (risk n w hw)
  exact safe _ ⟨_, .inr ⟨(r,b), ⟨hr, Set.mem_univ _⟩, rfl⟩, rfl⟩
    (policy_exploits eval v b s pin claim r live top prices total (le_max_left ..) solvent high)

theorem pinned_of_base (cap : BoundedLoss W eval claim)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool)
    (can : Moving.Protects W eval (Moving.scale s (fun _ => 1 / 8)) claim)
    (C : Set (Rule σ Φ)) (count : C.Countable) :
    ∃ P : Market (Option Φ) ℚ, UnitPrices P ∧ (∀ n, P n (leg pin claim n) = 1 / 2) ∧
      IsLogicalInductorStream (worlds W) (pay eval)
        ((fun r => execute s pin claim r P) '' C) P := by
  obtain ⟨D, ct, transfer⟩ := register cap live top s pin count
  obtain ⟨P, prices, safe⟩ := can D ct
  exact ⟨publish pin claim P, publish_unit pin claim prices,
    fun n => congrArg Prod.fst (quote_answer s pin claim n (P n)), transfer P prices safe⟩

theorem protects_of_base (cap : BoundedLoss W eval claim)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool)
    (can : Moving.Protects W eval (Moving.scale s (fun _ => 1 / 8)) claim) :
    Protects W eval s pin claim := by
  intro C count
  obtain ⟨P, prices, _, safe⟩ := pinned_of_base cap live top pin can C count
  exact ⟨P, prices, safe⟩

theorem protects_iff (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool) :
    Protects W eval s pin claim ↔ Moving.Windows s := by
  constructor
  · intro safe
    by_contra lack
    exact not_protects live top pin (cap.attack unit zero lack) safe
  exact fun rich => protects_of_base cap live top pin
    ((scaled rich).protects unit live (fun n => top (claim n)) zero)

/-- Take the spread signal to be constant. The remaining information
is enough to answer every question about one designated price. -/
theorem one_leg (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool)
    (f : ℕ → ℚ → σ) :
    Moving.Protects (worlds W) (pay eval) f (leg pin claim) := by
  intro C count
  let t : ℕ → ℚ → ℕ := fun n _ => n
  have rich : Moving.Windows t := by
    refine ⟨1, one_pos, le_rfl, fun _ => 0, ⟨fun _ => le_rfl, 0, by simp⟩,
      fun n => ⟨n, fun l u _ lt _ => ?_⟩⟩
    obtain ⟨d, dl, du⟩ := exists_between lt
    exact ⟨d, dl, du, rfl⟩
  let build := fun r : σ → Policy (Option Φ) => fun a : ℚ × ℕ => r (f a.2 (1 - a.1))
  obtain ⟨P, prices, safe⟩ := (protects_iff cap unit zero live top pin).mpr rich _
    (count.image build)
  refine ⟨P, prices, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact safe _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩

end Rati.LogicalInduction.Universal.Effective.Spread
