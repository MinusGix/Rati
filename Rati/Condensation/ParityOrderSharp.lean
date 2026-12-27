/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderPair
import Rati.Condensation.RootCode
import Rati.Condensation.ParityOrder

/-!
# Sharp order of the cost of exact copies of the distinguished bit

For every inspection size from two through the whole block,
the extra price per pair is of order √(r/n). Both constants can be
chosen independently of the lengths and private masks.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Experiment

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {D Y : Type} [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

def lower := min (twoSlope p / √2) ((1 - 3 * p.p / 2) * bitSlope p / √8)

theorem lower_pos : 0 < lower p := lt_min (div_pos (twoSlope_pos p) (by positivity))
  (div_pos (mul_pos (by linarith only [p.small]) (bitSlope_pos p)) (by positivity))

theorem root_lower [Fintype S] (e : K.decisions = (bitChannel p).decisions)
    (a : h.ExactViews s d K r) (u : 2 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    n * binaryRate p.p + lower p * √((n:ℝ)*r) ≤ objective ν y s := by
  rcases u.eq_or_lt with w|w
  · subst r
    refine le_trans ?_ (two_bound p e a le_rfl b f g)
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)).trans_eq ?_
    rw [Nat.cast_ofNat,sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  refine le_trans ?_ (bit_root p e a w b f g)
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_div (by positivity)]
  ring

theorem root_le {v : ℝ} (e : K.decisions = (bitChannel p).decisions)
    (a : ExactCode (square p) read K n r v) (u : 2 ≤ r) (b : r ≤ n) :
    binaryRate p.p + lower p * √((r:ℝ)/n) ≤ v := by
  obtain ⟨F,S,i,j,ρ,z,s,d,h,c,t⟩ := a
  have q := root_lower p e t u b (y := fun i => words n read i ∘ z)
    (fun _ _ _ l => l) (info_pull h _).le
  have k : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ k
  rw [mul_add,mul_left_comm (n:ℝ) (lower p),Marginal.root_ratio k]
  exact q.trans c

theorem root_le_on {v : ℝ} (e : K.decisions = (bitChannel p).decisions)
    (a : ExactCodeOn h y K r v) (u : 2 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    binaryRate p.p + lower p * √((r:ℝ)/n) ≤ v := by
  obtain ⟨G,S,i,j,ρ,x,t,d,w,c,l⟩ := a
  have q := root_lower p e l u b (y := fun i => y i ∘ x)
    (fun i _ _ j => f i j) ((info_pull w _).trans_le g)
  have k : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ k
  rw [mul_add,mul_left_comm (n:ℝ) (lower p),Marginal.root_ratio k]
  exact q.trans c

end Rati.Condensation.NoisyParity.Words.Order
