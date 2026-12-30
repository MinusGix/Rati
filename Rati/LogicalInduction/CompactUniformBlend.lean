/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformGraded
import Rati.LogicalInduction.EffectiveReaderCompile

/-!
# Dense prices in a shrinking copy of the cube

One reference price vector respects the portfolio floors at every
date. A fixed positive fraction of the unit cube around that reference
suffices. Only density inside that copy is needed, and each claim on
each date may have a different set of permitted rational values.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}
variable {D : ℕ → Φ → Set ℚ} {A : Set ℚ} {x y ε : ℚ}

open Universal
open Universal.Effective.Reader (blend blend_safe)
open Universal.Effective.Reader.Compile (orders orders_eval orders_rank combine)

variable {p : Φ → ℚ} {c : ℚ}

def permitted (D : ℕ → Φ → Set ℚ) (p : Φ → ℚ) (c : ℚ) (n : ℕ) (j : Φ) :=
  {x | (1 - c) * p j + c * x ∈ D n j}

def translate (p : Φ → ℚ) (c : ℚ) (s : Policy Φ) : Policy Φ where
  day n h := orders p c 0 0 (s.day n fun t j => (1 - c) * p j + c * h t j)
  causal n _ := (orders_rank ..).trans (s.causal n _)

theorem translate_orders (p : Φ → ℚ) (c : ℚ) (s : Policy Φ) (P : Market Φ ℚ) :
    (translate p c s).toTrader P = s.toTrader (blend p c P) := by
  have eq : combine (blend p c P) (blend p c P) 0 = blend p c P := by
    funext i
    simp [combine]
  funext n
  have today := orders_eval p c P (n := 0) (Q := blend p c P) (A := 0)
    (fun _ lt => (Nat.not_lt_zero _ lt).elim)
    ((s.freeze (blend p c P)).day n)
  rw [eq] at today
  exact today

theorem translate_read (p : Φ → ℚ) (c : ℚ) (h : Described e) :
    Described fun u k => translate p c (e u k) :=
  fun k n P => (h k n (blend p c P)).map (orders p c 0 0)

theorem blend_market (pos : 0 < c) (le : c ≤ 1) (valid : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval p)
    (menus : ∀ n j, Dense (permitted D p c n j))
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (h : Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, 0 ≤ P u n j ∧ P u n j ≤ 1) ∧ (∀ u n j, P u n j ∈ D n j) ∧
      ∀ u, IsLogicalInductorStream W eval
        (Set.range fun k => (e u k).toTrader (P u)) (P u) := by
  obtain ⟨P, read, prices, ok, safe⟩ := graded menus unit (translate_read p c h)
  refine ⟨fun u => blend p c (P u), fun n =>
    (read n).map (fun q j => (1 - c) * p j + c * q j), fun u n j => ?_, ok, ?_⟩
  · obtain ⟨l, r⟩ := valid j
    obtain ⟨a, b⟩ := prices u n j
    have nn := sub_nonneg.mpr le
    refine ⟨add_nonneg (mul_nonneg nn l) (mul_nonneg pos.le a), ?_⟩
    change (1 - c) * p j + c * P u n j ≤ 1
    linarith only [mul_le_mul_of_nonneg_left r nn, mul_le_mul_of_nonneg_left b pos.le]
  rintro u _ ⟨k, rfl⟩
  apply blend_safe pos le ref
  exact safe u _ ⟨k, translate_orders ..⟩

end Uniform

end Rati.LogicalInduction.Compact
