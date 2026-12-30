/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixedCriterion
import Rati.LogicalInduction.EffectiveCornerSeparation

/-!
# Removing the advance trading calendar

For two single-bit readers with no common horizon the joint criterion
returns. If both digit positions are simultaneously unbounded, even a
calendar fixed before either policy sees a price can supply arbitrary
overlap at every resolution. The readers need at most one copy each.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Calendar Existence Adaptive Reader Finset

variable {a b : ℕ → ℕ}

open OpenFrontier

theorem subsequence (high : ¬ BddAbove (Set.range fun n => min (a n) (b n))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, i ≤ a (t i) ∧ i ≤ b (t i) := by
  obtain ⟨t, inc, hits⟩ := Spread.Digit.calendar high (fun n => 2 ^ n)
  have enough {i j : ℕ} (ok : 4 * 2 ^ i ≤ 2 ^ (j + 1)) : i ≤ j := by
    by_contra! lt
    have le := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) lt
    have pos : 0 < 2 ^ i := by positivity
    omega
  exact ⟨t, inc, fun i => ⟨enough (hits i).1, enough (hits i).2⟩⟩

/-- By the date of the (2m+1)-st observation, the observations m
through 2m still have open trades. Positions are numbered from zero. -/
theorem wide_of_subsequence {t : ℕ → ℕ} (inc : StrictMono t)
    (high : ∀ i, i ≤ a (t i) ∧ i ≤ b (t i)) :
    Relay.Deep (fun n => t (2*n+1)) a b := by
  intro M K
  let m := max M K
  let n := t (2*m+1)
  have sub : (Ico m (2*m+1)).image t ⊆
      (range n).filter (fun i => n ≤ t (2*i+1) ∧ M ≤ a i ∧ M ≤ b i) := by
    intro d mem
    obtain ⟨i, hi, rfl⟩ := mem_image.mp mem
    obtain ⟨lo, lt⟩ := mem_Ico.mp hi
    have mi : M ≤ i := (le_max_left ..).trans lo
    have le : m ≤ t i := lo.trans (inc.id_le _)
    exact mem_filter.mpr ⟨mem_range.mpr (inc lt), inc.monotone (by omega),
      mi.trans (high i).1, mi.trans (high i).2⟩
  refine ⟨n, lt_of_lt_of_le ?_ (card_le_card sub)⟩
  rw [card_image_of_injective _ inc.injective, Nat.card_Ico]
  unfold m
  omega

/-- No common restriction on where a policy may trade. -/
noncomputable def run (s : Bool) (a : ℕ → ℕ) (r : Bool → Policy Claim)
    (P : Prices) : Trader Claim ℚ :=
  fun n => (r (digit (a n) (P n (leg s n)))).toTrader P n

def Free (a b : ℕ → ℕ) : Prop :=
  ∀ L R : Set (Bool → Policy Claim), L.Countable → R.Countable →
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun r => run false a r P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun r => run true b r P) '' R) P

theorem of_joint (both : Spread.Feed.Protects bits bitPayoff (Spread.Digit.observe a b) id) :
    Free a b := by
  intro L R left right
  let l (r : Bool → Policy Claim) (z : Bool × Bool) := r z.1
  let q (r : Bool → Policy Claim) (z : Bool × Bool) := r z.2
  obtain ⟨P, prices, safe⟩ := both _ ((left.image l).union (right.image q))
  refine ⟨P, prices, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact safe _ ⟨l r, .inl ⟨r, hr, rfl⟩, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact safe _ ⟨q r, .inr ⟨r, hr, rfl⟩, rfl⟩

theorem free_attack (high : ¬ BddAbove (Set.range fun n => min (a n) (b n))) :
    ∃ h, (∀ n, n ≤ h n) ∧ ∃ d : Relay.Pair h, d.Wins a b ∧ d.Uniform a b := by
  obtain ⟨t, inc, fine⟩ := subsequence high
  exact ⟨_, fun n => (show n ≤ 2*n+1 by omega).trans (inc.id_le _),
    (wide_of_subsequence inc fine).attack⟩

theorem free_iff : Free a b ↔ BddAbove (Set.range fun n => min (a n) (b n)) := by
  refine ⟨fun safe => ?_, fun bounded =>
    of_joint (Spread.Digit.protects cap base_unit survives full bounded)⟩
  by_contra high
  obtain ⟨_, _, d, hit, _⟩ := free_attack high
  obtain ⟨P, prices, left, right⟩ := safe {d.policies false} {d.policies true}
    (Set.countable_singleton _) (Set.countable_singleton _)
  obtain ⟨s, gain⟩ := (hit P prices).2
  cases s
  · exact left _ ⟨_, rfl, rfl⟩ gain
  exact right _ ⟨_, rfl, rfl⟩ gain

theorem free_iff_joint :
    Free a b ↔ Spread.Feed.Protects bits bitPayoff (Spread.Digit.observe a b) id :=
  free_iff.trans (Spread.Digit.protects_iff cap base_unit fresh.zero survives full).symm

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed
