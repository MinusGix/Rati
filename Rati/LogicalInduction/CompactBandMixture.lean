/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandWindow
import Rati.LogicalInduction.CompactUniformMixture

/-!
# A sufficient condition for an arbitrary payoff system

A dated mixture of worlds can cover missing discounts in many
securities at once. Each surviving unit of mass contributes the
world's loss from face value. The prices need only be dense in
the remaining intervals. The common reference here pays full
face value on every claim.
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
open Universal (FiniteCost)
variable {M : ℕ → Set ℚ} {a : ℕ → ℚ} {l r : ℚ}
open Universal (Respects)
open Universal.Effective.Load (Schedule)
open Uniform (Supplies Dense pull permitted)

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {E : ℕ → Φ → Set ℚ} {z : Schedule W} {f : ℕ → Φ → ℚ}

theorem Window.dense {x b h : ℚ}
    (room : Window A h c) (pos : 0 < c) (le : c ≤ 1)
    (unit : 0 ≤ x ∧ x ≤ 1) (size : 0 ≤ b ∧ b ≤ c / 2) (low : h ≤ b * (1 - x)) :
    Dense {y | (1 - (1 - b)) * x + (1 - b) * ((1 - c / 2) * 1 + c / 2 * y) ∈ A} := by
  let d := b * (1 - x)
  let w := (1 - b) * (c / 2)
  have width : 0 < w := mul_pos (by linarith [size.2]) (half_pos pos)
  have high : d + w ≤ c := by
    have dx := mul_le_of_le_one_right size.1 (sub_le_self 1 unit.1)
    have dw := mul_le_of_le_one_left (half_pos pos).le (sub_le_self 1 size.1)
    unfold d w
    linarith only [dx, dw, size.2]
  intro l r lo gap hi
  obtain ⟨p, fit, left, right⟩ := room (d + w * (1 - r)) (d + w * (1 - l))
    (lt_add_of_le_of_pos low (mul_pos width (sub_pos.mpr hi)))
    (add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) width) _)
    ((add_lt_add_right (mul_lt_of_lt_one_right width (by linarith : 1 - l < 1)) _).trans_le high)
  refine ⟨1 - (1 - p - d) / w, ?_, ?_, ?_⟩
  · have eq : (1 - (1 - b)) * x + (1 - b) *
        ((1 - c / 2) * 1 + c / 2 * (1 - (1 - p - d) / w)) = p := by
      have drop : w * ((1 - p - d) / w) = 1 - p - d := mul_div_cancel₀ _ width.ne'
      unfold w d at *
      linarith only [drop]
    rw [Set.mem_ofPred_eq, eq]
    exact fit
  · rw [lt_sub_comm, div_lt_iff₀ width]
    linarith only [right]
  rw [sub_lt_comm, lt_div_iff₀ width]
  linarith only [left]

theorem supply_of_mixture (pos : 0 < c) (le : c ≤ 1)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval (fun _ => 1))
    (small : ∀ n, (z.book n).mass n ≤ c / 2)
    (cost : ∀ n j, 0 ≤ f n j)
    (paid : ∀ n j, 2 * f n j ≤ (z.book n).sum n (fun w => 1 - eval w j))
    (room : ∀ n j, Window (E n j) (f n j) c) : Supplies C V W eval E := by
  have full (n) := (small n).trans (by linarith : c / 2 ≤ 1)
  apply Uniform.mixture unit full
  let G := pull E (z.average eval) (fun n => 1 - z.fraction n)
  have menus (n j) : Dense (permitted G (fun _ => 1) (c / 2) n j) := by
    have cover := z.covers (pay := fun w _ => eval w j) (claim := fun _ => j) unit n
      (fun _ _ => rfl) (full n) (cost n j) (paid n j)
    obtain ⟨nn, cap⟩ := (z.book n).fraction_bounds n
    exact (room n j).dense pos le ((z.book n).average_unit unit n j)
      ⟨nn, cap.trans (small n)⟩ cover
  exact fun _ h => Uniform.blend_market (half_pos pos) (by linarith) (fun _ =>
    ⟨zero_le_one, le_rfl⟩) ref menus unit h

end Band

end Rati.LogicalInduction.Compact
