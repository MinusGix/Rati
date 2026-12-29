/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDensePolicy
import Rati.LogicalInduction.EffectiveDialogue

/-!
# Finite questions about a whole price row

After each published history a single permitted answer tape may determine
the day's orders for many different dialogues. If every finite part of
this tape occurs densely subject to the publication constraint, the market
can answer the dialogues truthfully and remain safe. The tape itself may
be impossible to realize.
-/

namespace Rati.LogicalInduction.Universal.Effective.DensePolicy

open Adaptive

variable {ι Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Independent coordinate constraints can be met with one common tolerance,
including at rows with prices zero or one. -/
theorem Everywhere.of_intervals {B : Φ → ℚ → Prop}
    (hit : ∀ j, ∀ l u : ℚ, 0 ≤ l → l < u → u ≤ 1 → ∃ d, l < d ∧ d < u ∧ B j d) :
    Everywhere (fun p => ∀ j, B j (p j)) := by
  intro x valid ε pos
  have nearby (j : Φ) : ∃ d : ℚ, (0 ≤ d ∧ d ≤ 1) ∧ |d - x j| ≤ ε ∧ B j d := by
    obtain ⟨lo, hi⟩ := valid j
    have gap : max 0 (x j - ε) < min 1 (x j + ε) := by
      apply max_lt
      · exact lt_min zero_lt_one (add_pos_of_nonneg_of_pos lo pos)
      exact lt_min ((sub_lt_self _ pos).trans_le hi)
        ((sub_lt_self _ pos).trans (lt_add_of_pos_right _ pos))
    obtain ⟨d, left, right, good⟩ := hit j _ _ (le_max_left ..) gap (min_le_left ..)
    obtain ⟨dl, leftGap⟩ := max_lt_iff.mp left
    obtain ⟨du, rightGap⟩ := lt_min_iff.mp right
    exact ⟨d, ⟨dl.le, du.le⟩, abs_sub_le_iff.mpr
      ⟨(sub_lt_iff_lt_add'.mpr rightGap).le, (sub_lt_comm.mp leftGap).le⟩, good⟩
  choose y spec using nearby
  exact ⟨y, fun j => (spec j).1, fun j => (spec j).2.1, fun j => (spec j).2.2⟩

namespace Questions

/-- Today's tape selects a policy, whose orders still see the whole published past. -/
noncomputable def execute (ask : (Φ → ℚ) → ι → Bool) (r : (ι → Bool) → Policy Φ)
    (P : Market Φ ℚ) : Trader Φ ℚ :=
  DensePolicy.execute (fun _ _ p => r (ask p)) P

/-- Every finite part of the tape can be realized near every unit row while
satisfying the constraint on publication. -/
def Center (ask : (Φ → ℚ) → ι → Bool) (R : (Φ → ℚ) → Prop) (v : ι → Bool) : Prop :=
  ∀ S : Finset ι, Everywhere (fun p => R p ∧ Reader.Match S (ask p) v)

theorem exists_market_on (ask : (Φ → ℚ) → ι → Bool)
    (R : (n : ℕ) → (Fin n → Φ → ℚ) → (Φ → ℚ) → Prop)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {A : Set (ι → Bool)} (truth : ∀ p, (∀ j, 0 ≤ p j ∧ p j ≤ 1) → ask p ∈ A)
    (centers : ∀ n h, ∃ v ∈ A, Center ask (R n h) v)
    {C : Set ((ι → Bool) → Policy Φ)} (count : C.Countable)
    (done : ∀ r ∈ C, Dialogue.Finishes A r) :
    ∃ P : Market Φ ℚ, Reader.UnitPrices P ∧ (∀ n, R n (fun i => P i.val) (P n)) ∧
      IsLogicalInductorStream W eval ((fun r => execute ask r P) '' C) P := by
  classical
  let z : (ι → Bool) → Policy Φ := fun _ => fixedPolicy 0
  let rules := Set.enumerateCountable count z
  have cover : C ⊆ Set.range rules := Set.subset_range_enumerate count z
  have ok (i) : Dialogue.Finishes A (rules i) := by
    have mem := Set.range_enumerateCountable_subset count z (Set.mem_range_self i)
    rcases mem with eq | h
    · change rules i = z at eq
      rw [eq]
      exact Dialogue.finishes_const _
    exact done _ h
  let r : ℕ → Rule Φ := fun i _ _ p => rules i (ask p)
  obtain ⟨P, prices, published, safe⟩ := DensePolicy.exists_market_on r R unit (by
    intro n h
    obtain ⟨v, hv, center⟩ := centers n h
    choose queries agree using fun i => ok i n h v hv
    refine ⟨fun i => (rules i v).day n h, fun i => (rules i v).causal n h, ?_⟩
    intro x valid ε pos
    obtain ⟨y, good, near, pub, matchAll⟩ :=
      center ((Finset.range (n + 1)).biUnion queries) x valid ε pos
    refine ⟨y, good, near, pub, fun i hi => agree i _ (truth y good) (matchAll.mono ?_)⟩
    exact fun _ hm => Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hm⟩)
  refine ⟨P, prices, published, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨i, rfl⟩ := cover hf
  exact safe _ ⟨i, rfl⟩

end Questions

end Rati.LogicalInduction.Universal.Effective.DensePolicy
