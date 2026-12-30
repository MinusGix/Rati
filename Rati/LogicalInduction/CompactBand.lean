/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformBlend
import Rati.LogicalInduction.CompactExistenceLanguage

/-!
# Which prices near settlement suffice?

Measure widths in discounts from one. On the fresh-claim stream
the constant all-true reference is always consistent. A fixed
positive interval of dense discounts therefore suffices to select
a safe market, uniformly in a family of adaptive policies.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Band

open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal)
open OpenFrontier Universal.Effective
open Adaptive (Policy)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)
variable {D : Prices} {A : Set ℚ} {P : Path} {u : Bits}
  {k i n : ℕ} {c : ℚ}

def constant (A : Set ℚ) : Prices := fun _ _ => A

def Covers (A : Set ℚ) (c : ℚ) :=
  ∀ l r, 0 < l → l < r → r < c → ∃ p ∈ A, l < 1 - p ∧ 1 - p < r

def NearOne (A : Set ℚ) := ∃ c, 0 < c ∧ c ≤ 1 ∧ Covers A c

theorem Covers.dense (h : Covers (D n i) c) (pos : 0 < c) :
    Uniform.Dense (Uniform.permitted D (fun _ => 1) c n i) := by
  intro a b left gap right
  obtain ⟨p, ok, l, r⟩ := h (c * (1 - b)) (c * (1 - a))
    (mul_pos pos (sub_pos.mpr right)) (mul_lt_mul_of_pos_left (by linarith) pos)
    (mul_lt_of_lt_one_right pos (by linarith))
  refine ⟨(p - (1 - c)) / c, ?_, (lt_div_iff₀ pos).mpr (by linarith),
    (div_lt_iff₀ pos).mpr (by linarith)⟩
  change (1 - c) * 1 + c * ((p - (1 - c)) / c) ∈ D n i
  rw [mul_div_cancel₀ _ pos.ne', mul_one, add_sub_cancel]
  exact ok

theorem reference (n : ℕ) : Universal.Respects (bits.atDay n) bitPayoff (fun _ => 1) := by
  intro q b bound _
  have eq : bitPayoff (fun _ => true) = fun _ => (1 : ℚ) := funext fun _ => by simp [bitPayoff]
  rw [← eq]
  exact bound _ (fun _ _ => rfl)

theorem unit : ∀ w ∈ bits.atDay 0, ∀ j, 0 ≤ bitPayoff w j ∧ bitPayoff w j ≤ 1 := by
  intro w _ j
  unfold bitPayoff
  split <;> norm_num

/-- The menus may differ across cells as long as one width works. -/
theorem market {C V : Type*} {e : (C → V) → ℕ → Policy ℕ}
    (pos : 0 < c) (le : c ≤ 1) (all : ∀ n i, Covers (D n i) c)
    (given : Uniform.Described e) :
    ∃ P : (C → V) → Path, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, 0 ≤ P u n j ∧ P u n j ≤ 1) ∧ (∀ u, Admits D (P u)) ∧
      ∀ u, Protects bits bitPayoff (fun k => (e u k).toTrader) (P u) :=
  Uniform.blend_market (D := D) pos le (fun _ => ⟨zero_le_one, le_rfl⟩) reference
    (fun n i => (all n i).dense pos) unit given

theorem adaptive (h : NearOne A) (e : ℕ → Policy ℕ) :
    ∃ P, Admits (constant A) P ∧ (∀ n j, 0 ≤ P n j ∧ P n j ≤ 1) ∧
      Protects bits bitPayoff (fun i => (e i).toTrader) P := by
  obtain ⟨c, pos, le, all⟩ := h
  have given : Uniform.Described (fun _ : Bits => e) := fun _ _ _ => Reads.const _
  obtain ⟨P, _, prices, legal, safe⟩ := market (D := constant A) pos le (fun _ _ => all) given
  exact ⟨_, legal (fun _ => false), prices _, safe _⟩

end Band

end Rati.LogicalInduction.Compact
