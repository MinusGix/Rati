/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueDrop

/-!
# The unique hardest noise for a public conversation
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable {n m : Noise} {q r x y : ℝ}

theorem rises (lo : m.p ≤ switchNoise.p) (up : n.p < m.p) : value n < value m := by
  rw [(full_iff n).mpr (up.le.trans lo),(full_iff m).mpr lo]
  exact full_price_strict up

theorem drop (hi : switchNoise.p ≤ n.p) (up : n.p < m.p) :
    value m ≤ value n - (binEntropy m.p - binEntropy n.p) / 200 := by
  obtain ⟨q,r,u⟩ := (partial_iff n).mpr hi
  obtain ⟨x,y,v⟩ := (partial_iff m).mpr (hi.trans up.le)
  exact u.drop_from v up u.caps.1 u.caps.2

theorem falls (hi : switchNoise.p ≤ n.p) (up : n.p < m.p) : value m < value n :=
  (drop hi up).trans_lt (sub_lt_self _ (div_pos (sub_pos.mpr (Parallel.flip_lt up))
    (by norm_num)))

theorem Pin.strict (u : Pin n q r) (v : Pin m x y) (up : n.p < m.p) :
    x < q ∧ y < r :=
  u.shrink v up (falls ((partial_iff n).mp ⟨q,r,u⟩) up)

/-- The hardest noise for one reply, hence for any positive
number of replies, is exactly the point of coexistence. -/
theorem peak (n : Noise) :
    value n ≤ value switchNoise ∧ (value n = value switchNoise ↔ n = switchNoise) := by
  rcases lt_trichotomy n.p switchNoise.p with l|e|h
  · have a := rises le_rfl l
    exact ⟨a.le,iff_of_false a.ne (fun k => l.ne (congrArg Noise.p k))⟩
  · rw [Noise.p_injective e]
    simp
  have a := falls le_rfl h
  exact ⟨a.le,iff_of_false a.ne (fun k => h.ne (congrArg Noise.p k.symm))⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
