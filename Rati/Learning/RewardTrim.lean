/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.RewardWidths

/-!
# Reducing decision tables without adding actions

Pick a best action for each of the two intermediate states. In
each row, raising every entry to at least the payoff of the
other state's best action leaves the optimal value unchanged.
The remaining row ranges are precisely the two widths.
-/

noncomputable section
namespace Rati.Learning.Channel.Intermediate
open Set Rati.Math

variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]

/-- Improving every action, possibly by a different action, can
only increase the optimal payoff. -/
theorem optimum_mono (K : Channel X Y ℝ) {u v : X → A → ℝ}
    (h : ∀ a, ∃ b, ∀ x, u x a ≤ v x b) : K.optimum u ≤ K.optimum v := by
  rw [optimum_sum,optimum_sum]
  refine Finset.sum_le_sum fun y _ => finMax_le_iff.mpr fun a => ?_
  obtain ⟨b,t⟩ := h a
  exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (t x) ((K x).nonneg y)).trans
    (le_finMax (fun s => ∑ x, K x y * v x s) b)

variable (v : Bool → A → ℝ) (m : Bool → A)

def trimmed (i : Bool) (a : A) := max (v i a) (v i (m (!i)))

theorem optimum_trimmed (K : Channel Bool Y ℝ) (h : ∀ i a, v i a ≤ v i (m i)) :
    K.optimum (trimmed v m) = K.optimum v := by
  apply le_antisymm _ (optimum_mono K fun a => ⟨a,fun _ => le_max_left _ _⟩)
  apply optimum_mono
  intro a
  by_cases x : v false a ≤ v false (m true)
  · refine ⟨m true,?_⟩
    rintro (_|_)
    · exact max_le x le_rfl
    exact max_le (h _ _) (h _ _)
  by_cases y : v true a ≤ v true (m false)
  · refine ⟨m false,?_⟩
    rintro (_|_)
    · exact max_le (h _ _) (h _ _)
    exact max_le y le_rfl
  refine ⟨a,?_⟩
  rintro (_|_)
  · exact max_le le_rfl (le_of_not_ge x)
  exact max_le le_rfl (le_of_not_ge y)

/-- Take the same action type on both sides. The additive offset
does not depend on what is done with the bit. -/
theorem trim (C : Channel X Bool ℝ) {W : Set (X → ℝ)} {u : X → A → ℝ}
    (b : u ∈ tests W) :
    ∃ t ∈ tests (A := A) (weights C W), ∃ c : ℝ,
      ∀ {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ),
        (K.comp C).optimum u = c + K.optimum t := by
  let z := reduce C u
  choose d r using fun i => finMax_exists (z i)
  have h (i a) : z i a ≤ z i (d i) := (le_finMax (z i) a).trans_eq (r i)
  let p (i) := z i (d (!i))
  let t (i a) := trimmed z d i a - p i
  let q (x i) := u x (d i)
  obtain ⟨w,g,f⟩ := b
  have l : widths C q ∈ weights C W := by
    refine ⟨⟨q,⟨w,g,fun x i => f x (d i)⟩,rfl⟩,?_⟩
    exact fun i => sub_nonneg.mpr (h _ _)
  refine ⟨t,⟨_,l,fun i a => ⟨sub_nonneg.mpr (le_max_right _ _),
    sub_le_sub (max_le (h i a) (h i _)) le_rfl⟩⟩,∑ i, p i,fun K => ?_⟩
  rw [optimum_comp,← optimum_trimmed z d K h,
    row_affine K (v := t) p zero_le_one (by intro i a; unfold t; ring),one_mul]

end Rati.Learning.Channel.Intermediate
