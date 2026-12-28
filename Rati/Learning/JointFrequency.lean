/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Occupation

/-! # Comparing two weighted decisions on the same history -/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}

variable {p q r : ℕ → Prop}

theorem fraction_sub_le (hw : ∀ i, 0 ≤ w i) (h : ∀ i, p i → ¬q i → r i) (n : ℕ) :
    fraction w p n - fraction w q n ≤ fraction w r n := by
  unfold fraction
  rw [← mean_sub]
  refine mean_mono hw (fun i => ?_) n
  split_ifs <;> norm_num
  grind

theorem fraction_diff (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, r i → p i)
    (hq : ∀ i, r i → ¬q i) (h : ∀ i, q i → p i) (n : ℕ) :
    fraction w r n ≤ fraction w p n - fraction w q n := by
  unfold fraction
  rw [← mean_sub]
  refine mean_mono hw (fun i => ?_) n
  split_ifs <;> norm_num <;> grind

end Rati.Learning.Occupation
