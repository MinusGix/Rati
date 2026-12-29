/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A continuous path near a finite list

If each value of a continuous real path is within r of one of
k numbers, the endpoints are at distance at most 2kr.
-/

public section
namespace Rati.Math
open Set

variable {B : Type*} [Fintype B] [Nonempty B] {f : ℝ → ℝ} {v : B → ℝ} {r : ℝ}

private theorem range_bound (hc : ContinuousOn f (Icc 0 1)) (hr : 0 ≤ r)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b, |f t - v b| ≤ r) :
    f 1 - f 0 ≤ 2 * (Fintype.card B : ℝ) * r := by
  let k := Fintype.card B
  have hk : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos
  by_contra! hd
  let d := (f 1 - f 0) / k
  have he : 2*r < d := (lt_div_iff₀ hk).mpr (by linarith)
  have hd' : 0 < d := by linarith
  have hu : (k : ℝ) * d = f 1 - f 0 := mul_div_cancel₀ _ hk.ne'
  have hab (i : Fin (k+1)) : f 0 + i.val * d ∈ Icc (f 0) (f 1) := by
    have hi : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith only [hu, mul_le_mul_of_nonneg_right hi hd'.le]⟩
  have hs (i : Fin (k+1)) : ∃ b, |f 0 + i.val * d - v b| ≤ r := by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc (hab i)
    rw [← e]
    exact h t ht
  choose b hb using hs
  have hn (i j : Fin (k+1)) (hij : i < j) : b i ≠ b j := by
    intro h'
    have hi : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hh := (abs_le.mp (hb i)).1
    rw [h'] at hh
    linarith only [he, hh, (abs_le.mp (hb j)).2, mul_le_mul_of_nonneg_right hi hd'.le]
  have hin : Function.Injective b := fun i j h => le_antisymm
    (not_lt.mp fun e => hn j i e h.symm) (not_lt.mp fun e => hn i j e h)
  have hh := Fintype.card_le_of_injective b hin
  rw [Fintype.card_fin] at hh
  exact (Nat.not_succ_le_self k) hh

theorem approximate_range (hc : ContinuousOn f (Icc 0 1)) (hr : 0 ≤ r)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b, |f t - v b| ≤ r) :
    |f 1 - f 0| ≤ 2 * (Fintype.card B : ℝ) * r := by
  have hn := range_bound (f := fun t => -f t) (v := fun b => -v b) hc.neg hr (by
    intro t ht
    obtain ⟨b, hb⟩ := h t ht
    exact ⟨b, by simpa only [neg_sub_neg, abs_sub_comm] using hb⟩)
  exact abs_le.mpr ⟨by linarith only [hn], range_bound hc hr h⟩

end Rati.Math
