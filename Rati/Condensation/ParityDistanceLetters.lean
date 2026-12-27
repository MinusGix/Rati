/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistanceBit
import Rati.Condensation.DivergenceTree

/-!
# Total excess bounds the sum of squared decision errors

Expose the earlier pairs, then compare at each position in both
directions. Forgetting the earlier pairs preserves the comparison
from the bit. The costs are additive even for nonexchangeable codes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distance
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

variable (p : Noise) {D F S Y : Type} [Fintype F] [Fintype D] [Fintype S]
    {ν : Law F} {n r : ℕ} {C ε v : ℝ} {K : Channel State D ℝ}
    {z : F → Fin n → State} {s : F → S} {x : F → State} {y : Bool → F → Y}

/-- The visible message can depend on the entire word. -/
def past (h : ν.Push ((square p).iid n) z) (s : F → S) (i : Fin n) :=
  (h.letter i).observe (reveal z s (Finset.Iio i))

theorem Controls.past_sq [Nonempty S] (a : Controls p C) (u : 0 < C)
    (h : ν.Push ((square p).iid n) z) (s : F → S) :
    ∑ i, max ((bitChannel p).deficiency (past p h s i) ^ 2)
      ((past p h s i).deficiency (bitChannel p) ^ 2) ≤ C * whole p ν z s Finset.univ := by
  rw [← sub_zero (whole p ν z s Finset.univ),← whole_empty (s := s) (z := z) (ν := ν) p,
    ← Relative.telescope (whole p ν z s),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨l,r⟩ := a (past p h s i)
  refine (max_le l r).trans (mul_le_mul_of_nonneg_left ?_ u.le)
  rw [past,channelDefect_observe]
  exact single_le_increment p (by simp)

theorem Controls.letter_sq [Nonempty S] (a : Controls p C) (u : 0 < C)
    (h : ν.Push ((square p).iid n) z) (s : F → S) :
    ∑ i, (bitChannel p).deficiency ((h.letter i).observe s) ^ 2 ≤
      C * whole p ν z s Finset.univ := by
  classical
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (a.past_sq p u h s)
  have k : (past p h s i).BlackwellDominates ((h.letter i).observe s) :=
    ⟨_,(h.letter i).observe_map (reveal z s (Finset.Iio i)) Prod.snd⟩
  exact (pow_le_pow_left₀ Channel.deficiency_nonneg
    (Channel.deficiency_mono (Channel.BlackwellDominates.refl _) k) _).trans (le_max_left _ _)

/-- Different targets and tolerances at different positions are
allowed. Only the ability to simulate the targets is used. -/
theorem Controls.targets [Nonempty D] (a : Controls p C) (u : 0 < C)
    (h : ν.Push ((square p).iid n) z) (s : F → S)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read))
    (L : Fin n → Channel State D ℝ) (e : Fin n → ℝ)
    (b : ∀ i, ((h.letter i).observe s).Simulates (L i) (e i)) :
    ∑ i, (max ((bitChannel p).deficiency (L i) - e i) 0) ^ 2 ≤
      C * (objective ν y s - n * binaryRate p.p) := by
  have : Nonempty S := ν.nonempty.map s
  refine le_trans ?_ ((a.letter_sq p u h s).trans
    (mul_le_mul_of_nonneg_left (bills p h f g s).1 u.le))
  refine Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_iff_le_add.mpr ?_)
      Channel.deficiency_nonneg) _
  exact (Channel.deficiency_triangle _ _ _).trans
    (add_le_add le_rfl (Channel.simulates_iff_deficiency.mp (b i)))

end Rati.Condensation.NoisyParity.Words.Distance
