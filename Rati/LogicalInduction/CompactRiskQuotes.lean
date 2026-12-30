/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskTable
import Rati.LogicalInduction.CompactRiskFace
import Rati.LogicalInduction.CompactRiskTransfer
import Rati.LogicalInduction.CompactBandMixture

/-!
# Market cells as affine changes of the hidden prices

Introduce auxiliary copies of each claim, one per precision,
all with exactly the same payoff. The table supplies an affine
change for each copy at each date. The hidden prices can always
be chosen on the required menus.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open AdaptiveGraded GradedClaims
open Load (Schedule)
open Uniform (Recode Described Supplies)

variable {a : ℕ → ℚ} {C V : Type*} {i k : ℕ}
  {X Y : Market (ℕ × Φ) ℚ} {e : (C → V) → ℕ → Policy Φ}

def copy (eval : World → Φ → ℚ) (w : World) (i : ℕ × Φ) := eval w i.2

theorem Cube.copy (h : Cube W eval) : Cube W (copy eval) where
  unit w live i := h.unit w live i.2
  near n F ε pos := h.near.approx n F Prod.snd (fun _ => ε) (fun _ => pos)

namespace Table

variable (T : Table W eval D c a)

def entry (n : ℕ) (i : ℕ × Φ) := T.row (T.cell n i)

def anchor (n : ℕ) (i : ℕ × Φ) := (T.entry n i).average eval n i.2

def weight (n : ℕ) (i : ℕ × Φ) := 1 - (T.entry n i).fraction n

def compiler := Uniform.affine T.anchor T.weight

def change (n : ℕ) (i : ℕ × Φ) (x : ℚ) :=
  (1 - T.weight n i) * T.anchor n i + T.weight n i * x

def request (n : ℕ) (i : ℕ × Φ) := {x | T.change n i x ∈ D n i.2}

theorem lookup (X : Market (ℕ × Φ) ℚ) (n : ℕ) (i : ℕ × Φ) :
    T.compiler.market X n i = T.change n i (X n i) := rfl

theorem causal : Moving.Causal T.compiler.market := by
  intro P Q n eq
  funext i
  rw [lookup, lookup, eq n le_rfl]

theorem supply (h : Cube W eval) (pos : 0 < c) (le : c ≤ 1) :
    Supplies C V W (copy eval) T.request := by
  let p : (ℕ × Φ) → ℚ := fun _ => 1
  have dense (n i) : Uniform.Dense (Uniform.permitted T.request p (c / 2) n i) := by
    let z := T.entry n i
    have small : (z.book n).mass n ≤ c / 2 := T.small _ _
    have nn : 0 ≤ width z eval n i.2 := by
      apply div_nonneg _ (by norm_num)
      exact (z.book n).nonneg (fun w hw =>
        sub_nonneg.mpr (h.unit w (W.anti (Nat.zero_le _) hw) i.2).2)
    have cover := z.covers (pay := fun w _ => eval w i.2) (claim := fun _ => i.2) h.unit n
      (fun _ _ => rfl) (small.trans (by linarith)) nn (by unfold width; linarith)
    obtain ⟨nn, cap⟩ := (z.book n).fraction_bounds n
    exact (T.room n i).dense pos le ((z.book n).average_unit h.unit n i.2)
      ⟨nn, cap.trans small⟩ cover
  exact fun _ ok => Uniform.blend_market (half_pos pos) (by linarith)
    (fun _ => ⟨zero_le_one, le_rfl⟩) h.copy.reference dense h.copy.unit ok

theorem unit (h : Cube W eval) (le : c ≤ 1)
    (prices : Reader.UnitPrices X) : Reader.UnitPrices (T.compiler.market X) := by
  intro n j
  have bases : 0 ≤ T.anchor n j ∧ T.anchor n j ≤ 1 :=
    ((T.entry n j).book n).average_unit h.unit n j.2
  have part : 0 ≤ T.weight n j ∧ T.weight n j ≤ 1 := by
    obtain ⟨nn, cap⟩ := ((T.entry n j).book n).fraction_bounds n
    exact ⟨sub_nonneg.mpr (cap.trans ((T.small _ n).trans (by linarith))), sub_le_self _ nn⟩
  rw [lookup, change]
  have left := sub_nonneg.mpr part.2
  exact ⟨add_nonneg (mul_nonneg left bases.1) (mul_nonneg part.1 (prices n j).1),
    by linarith only [mul_le_mul_of_nonneg_left bases.2 left,
      mul_le_mul_of_nonneg_left (prices n j).2 part.1]⟩

end Table

end Risk

end Rati.LogicalInduction.Compact
