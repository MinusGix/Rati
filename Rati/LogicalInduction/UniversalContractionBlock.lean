/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRadius
import Rati.LogicalInduction.UniversalSums

/-!
# Comparing two price paths over overlapping blocks

For a unit portfolio chosen afresh each day, the sum of its absolute
price changes over the next L nights is at most L times the variation
budget. A unit portfolio can also witness the worst relative disagreement
of two quotes to arbitrary accuracy, including over an incomplete field.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
  {s : Set World} {p p' : Φ → R} {K K' V ε : R} {m n : ℕ}

/-- Both quotes lie between the same portfolio floors and ceilings. -/
theorem Centered.within_one (a : Centered s eval p K) (b : Centered s eval p' K')
    (live : s.Nonempty) : Within s eval p p' 1 := by
  intro q d hd width
  have floor {u v : Φ → R} {k l : R} (h : Centered s eval u k) (g : Centered s eval v l) :
      value u q - d ≤ value v q := by
    have nn := BooleanFrontier.centered_nonneg g live
    refine g.respects nn (Within.refl s eval v (by positivity)) q _ ?_ live
    intro w hw
    linarith [(abs_le.mp (h.abs_le_spread width hd w hw)).1]
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith [floor b a], by linarith [floor a b]⟩

/-- Near attainment for the relative price error. The coarse bound deals
with exact replication at spread zero, where normalization is unavailable. -/
theorem Within.witness [Archimedean R] (coarse : Within s eval p p' 1) (pos : 0 < ε) :
    ∃ (e : R) (q : Portfolio Φ R), 0 ≤ e ∧ e ≤ 1 ∧ Spread s eval q 1 ∧
      Within s eval p p' e ∧ e ≤ |value p q - value p' q| + ε := by
  let f (q : Portfolio Φ R) := |value p q - value p' q|
  let S := f '' {q | Spread s eval q 1}
  have live : S.Nonempty := ⟨_, 0, fun _ _ _ _ => by simp, rfl⟩
  have cap : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, unit, rfl⟩
    simpa [f] using coarse q 1 zero_le_one unit
  obtain ⟨_, ⟨q, unit, rfl⟩, near⟩ := near_max live cap pos
  refine ⟨min 1 (f q + ε), q, le_min zero_le_one (add_nonneg (abs_nonneg _) pos.le),
    min_le_left .., unit, ?_, min_le_right ..⟩
  intro r d hd width
  rcases hd.eq_or_lt with rfl | pos'
  · simpa using coarse r _ le_rfl width
  rw [← div_le_iff₀ pos']
  refine le_min ((div_le_iff₀ pos').mpr (coarse _ _ hd width)) ?_
  have high := near _ ⟨_, width.normalize pos', rfl⟩
  unfold f at high ⊢
  rwa [value_smul, value_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr pos'),
    inv_mul_eq_div] at high

/-- Each night contributes to at most L overlapping tests. At offset j
the tested portfolio is j nights old, hence still has spread at most one. -/
theorem VariationAt.block_sum (var : VariationAt W eval P m V)
    (live : ∀ i, (W.atDay i).Nonempty) (hn : m ≤ n) (H : Trader Φ R)
    (unit : ∀ i ∈ Ico m n, Spread (W.atDay i) eval (H i) 1) (L : ℕ) :
    ∑ i ∈ Ico m n, |value (P (i + L)) (H i) - value (P i) (H i)| ≤ L * V := by
  induction L with
  | zero => simp
  | succ L ih =>
    have night : ∑ i ∈ Ico m n, |tick P (i + L) (H i)| ≤ V := by
      have bound := (var.later (Nat.le_add_right m L)) (n + L) (Nat.add_le_add_right hn L)
        (live _) (fun j => H (j - L)) (by
          intro j hj
          obtain ⟨a, b⟩ := mem_Ico.mp hj
          exact (unit _ (mem_Ico.mpr ⟨by omega, by omega⟩)).mono (W.anti (Nat.sub_le j L)))
      rw [← sum_Ico_add'] at bound
      simpa using bound
    simp only [Nat.cast_succ, add_mul, one_mul, add_comm ((L : R) * V) V]
    refine le_trans (sum_le_sum fun i _ => abs_sub_le _ (value (P (i + L)) (H i)) _) ?_
    rw [sum_add_distrib]
    exact add_le_add night ih

end Rati.LogicalInduction.Universal
