/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerSeparation
import Rati.LogicalInduction.EffectiveSpreadMenus
import Rati.LogicalInduction.EffectiveDialogueExamples

/-!
# Which information about two prices can be published?

The reference and each new copy can always pay either zero or one.
After today the copy pays exactly what the reference pays. A trade
of one copy against one reference earns the price difference, less
one if the reference pays and the new copy fails.
-/

namespace Rati.LogicalInduction.Universal.Effective.Examples.Spread

open Adaptive OpenFrontier Corner Reader Effective.Spread

/- Two separate readers see the denominators of 1 and 51/100.
At a spread of 49/100 the first order is only partway down the
ramp. The second reader sells one full share. At equality both buy. -/
#guard Signal.limit 0 == 1/2
#guard Ramp.order 0 (1 : ℚ).den (1 - 51/100) == 17/25
#guard Ramp.order 0 (51/100 : ℚ).den (1 - 51/100) == -1
#guard Ramp.order 0 1 (1/2) == 1
#guard Ramp.order 0 100 (1/2) == 1

/-- Seeing either quote in full is safe. The choice can switch on a calendar. -/
theorem either_price (pin : ℕ → Bool) :
    Moving.Protects stream payout (fun _ d => 1 - d) (Effective.Spread.leg pin id) :=
  one_leg cap base_unit fresh.zero survives full pin _

/-- The two policies use exactly the same expression template. -/
theorem denominators :
    ¬ Separate bits bitPayoff Rat.den Rat.den id ∧
    ∀ P : Prices, UnitPrices P → ExploitsStream stream payout P
      (joint Rat.den Rat.den id (together (Ramp.policy id) (Ramp.policy id)) P) := by
  have win := Ramp.denominators cap base_unit fresh.zero
  exact ⟨win.impossible, win.combined⟩

/-- One finite response and the other price in full are safe together. -/
theorem one_coarse {σ : Type*} (f : ℚ → σ) (finite : (Set.range f).Finite) :
    Joint bits bitPayoff f id id :=
  (joint_iff cap base_unit fresh.zero survives full).mpr (.inl (somewhere_of_finite finite))

open Query.Denominator in
/-- The only change is a requirement to finish when all replies are negative. -/
theorem one_more_tape :
    ¬ Query.Separate bits bitPayoff test test id (Dialogue.truthful test) (Dialogue.truthful test) ∧
    Query.Protects bits bitPayoff test test id (insert silent (Dialogue.truthful test))
      (Dialogue.truthful test) := by
  constructor
  · exact (separate_iff cap base_unit fresh.zero survives full (Set.Subset.rfl)
      (Set.Subset.rfl)).not.mpr (not_or.mpr ⟨impossible, impossible⟩)
  exact (protects_iff cap base_unit fresh.zero survives full (Set.subset_insert _ _)
    (Set.Subset.rfl)).mpr (.inl (Set.mem_insert ..))

/-- When no firm can buy before listing, any two countable groups
making finite choices are safe together. Pooling two bits can fail. -/
theorem pooling (L R : Set Corner.Menu) (ls : L.Countable) (rs : R.Countable) :
    (∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run true P) '' R) P) ∧
    Feed.Wins bits bitPayoff (Digit.observe id id) id :=
  ⟨separation.1 L R ls rs, separation.2⟩

/-- The deeper bit alternates sides. Every date has a shallow bit. -/
theorem alternating :
    Feed.Protects bits bitPayoff (Digit.observe (fun n => if n % 2 = 0 then n else 0)
      (fun n => if n % 2 = 0 then 0 else n)) id := by
  apply Digit.protects cap base_unit survives full
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases h : n % 2 = 0 <;> simp [h]

theorem display {A : Display.Menu} (half : ∀ n b, 1 / 2 ∈ A n b)
    (shape : ∀ n b, (A n b).Finite ∨ Set.Icc 0 1 ⊆ A n b) :
    Display.Permits bits bitPayoff id A ↔ Display.Apart A :=
  Display.permits_iff cap base_unit fresh.zero survives full half shape

/-- Uniformly small tails suffice for publishing an answer, but
here an entire quote is available despite the lack of such tails. -/
theorem no_tails (pin : ℕ → Bool) :
    let pick := Effective.Spread.leg pin id
    let pay := fun w n => payout w (pick n)
    Load.Cost stream pay (fun _ => 1) ∧ ¬ Load.TailWindows stream pay (fun _ d => 1 - d) ∧
      Moving.Protects stream payout (fun _ d => 1 - d) pick := by
  intro pick pay
  have zero (i) : pay none i = 0 := rfl
  have days : Load.OpenDays stream pay :=
    ⟨fun n w hw => unit w (stream.anti (Nat.zero_le n) hw) (pick n),
      fun n => ⟨none, none_live n, zero n⟩⟩
  refine ⟨⟨fun _ => zero_le_one, 1, fun x hx n => ?_⟩, ?_, either_price pin⟩
  · cases n with
    | zero => simp
    | succ m => simpa only [zero, sub_zero] using hx.2 m none (none_live m)
  rintro ⟨c, pos, _, a, tails, hits⟩
  obtain ⟨n, _, quiet⟩ := tails.pointwise days 0 (half_pos pos)
  obtain ⟨b, dense⟩ := hits n
  exact Dialogue.no_dense_of_injective (s := fun d => 1 - d) sub_right_injective
    ((quiet n le_rfl).trans_lt (half_lt_self pos)) dense

end Rati.LogicalInduction.Universal.Effective.Examples.Spread
