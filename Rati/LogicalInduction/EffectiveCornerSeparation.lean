/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerReader
import Rati.LogicalInduction.EffectiveSpreadFeedDigit
import Rati.LogicalInduction.EffectiveSpreadQueryDenominator
import Rati.LogicalInduction.EffectiveDialogueProtocol

/-!
# Pooling two bits changes which markets exist

With one new listing a day two separate readers may each choose
among any finite number of order lists. Even a countable family on
each side can be protected. A single reader pooling two bits defeats
all markets when both digits get arbitrarily deep at the same times.
It trades only the common claim and the newest listing.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

open OpenFrontier Existence Finset Adaptive Reader

variable {P Q : Prices} {n : ℕ}

open Effective.Spread

theorem base_unit (w : ℕ → Bool) (_ : w ∈ bits.atDay 0) (j : ℕ) :
    0 ≤ bitPayoff w j ∧ bitPayoff w j ≤ 1 := by
  unfold bitPayoff
  split <;> norm_num

theorem fresh : Fresh bits bitPayoff id := by
  refine ⟨fun n => ⟨fun i => decide (i ≠ n), fun i lt => decide_eq_true lt.ne, ?_⟩,
    fun n w hw => ?_⟩
  · simp [bitPayoff]
  simp [bitPayoff, hw n (Nat.lt_succ_self _)]

theorem survives : (fun _ => true) ∈ bits.limit :=
  Set.mem_iInter.mpr fun _ _ _ => rfl

theorem full (i : ℕ) : bitPayoff (fun _ => true) i = 1 := rfl

theorem cap : BoundedLoss bits bitPayoff id := of_fresh fresh base_unit

/-- Both bits may depend on the calendar, but the two positions are fixed
before the market is announced. A winning reader can use two assets. -/
theorem pool_iff {i j : ℕ → ℕ} :
    (∀ C : Set (Bool × Bool → Policy Claim), C.Countable →
      (∀ r ∈ C, Feed.Two id r) →
      ∃ P : Prices, UnitPrices P ∧ IsLogicalInductorStream stream payout
        ((fun r => Feed.run (Digit.observe i j) id r P) '' C) P) ↔
      BddAbove (Set.range fun n => min (i n) (j n)) := by
  constructor
  · intro can
    by_contra big
    obtain ⟨r, two, beats⟩ := Digit.wins cap base_unit fresh.zero big
    obtain ⟨P, prices, safe⟩ := can {r} (Set.countable_singleton r)
      (fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ two)
    exact safe _ ⟨r, rfl, rfl⟩ (beats P prices)
  exact fun bounded C count _ => Digit.protects cap base_unit survives full bounded C count

/-- The very same policy is used on every market. Its choice can be
simulated by neither group of finite readers working independently. -/
theorem separation :
    (∀ L R : Set Menu, L.Countable → R.Countable →
      ∃ P : Prices, UnitPrices P ∧
        IsLogicalInductorStream stream payout ((fun s => s.run false P) '' L) P ∧
        IsLogicalInductorStream stream payout ((fun s => s.run true P) '' R) P) ∧
    Feed.Wins bits bitPayoff (Digit.observe id id) id := by
  refine ⟨fun _ _ => Menu.protects, Digit.wins cap base_unit fresh.zero ?_⟩
  rintro ⟨M, upper⟩
  have h : min (M + 1) (M + 1) ≤ M := upper (Set.mem_range_self (M + 1))
  omega

/-- A procedure terminating on every tape fits the separate-reader
theorem for any yes/no questions about the price. -/
def Menu.dialogue {ι : Type*} (f : ι → ℚ → Bool)
    (r : (ι → Bool) → Policy Claim) (done : Dialogue.Finishes Set.univ r)
    (trades : Feed.Two id r) : Menu where
  choose x := r (answers f x)
  finite n h := by
    classical
    obtain ⟨F, same⟩ := Dialogue.finishes_univ_iff.mp done n h
    let expand (y : F → Bool) (i : ι) := if h : i ∈ F then y ⟨i,h⟩ else false
    refine (Set.finite_range (fun y => (r (expand y)).day n h)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨fun i => answers f x i.val, same _ _ fun i hi => dite_eq_left hi⟩
  listed x n h j lt mem := by
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    rcases trades n h (answers f x) u hu with one | two
    · simp [one] at eq
    exact lt.ne (Option.some.inj (two.symm.trans eq))

/-- On truthful tapes alone, even two separate readers of the
denominator questions suffice. The sale tester uses only two claims. -/
theorem search :
    ∃ r : (ℕ → Bool) → Policy Claim, Feed.Two id r ∧
      Dialogue.Finishes (Dialogue.truthful Query.Denominator.test) r ∧
      Defeats bits bitPayoff (answers Query.Denominator.test)
        (answers Query.Denominator.test) id r r := by
  let r := Ramp.policy (id : ℕ → ℕ)
  refine ⟨r ∘ Query.Denominator.first, ?_,
    Query.Denominator.finishes Query.Denominator.impossible r, fun P prices => ?_⟩
  · intro n h b
    simp [r, Ramp.policy, Orders.policy]
  simp only [Query.Denominator.read_first]
  exact Ramp.denominators cap base_unit fresh.zero P prices

end Rati.LogicalInduction.Universal.Effective.Corner
