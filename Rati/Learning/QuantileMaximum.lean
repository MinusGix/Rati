/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.QuantileScale

/-! # Two-sided stochastic order of a maximum

Use the larger of the two scales, allowing the order between
them to vary and the observations to be dependent.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Filter Set
open scoped Topology

variable {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {Q : ∀ n, ProbDist (Y n) ℝ}
    {z w : ∀ n, Y n → ℝ} {r s : ℕ → ℝ}

theorem QuantileScale.maximum (h : QuantileScale Q z r) (g : QuantileScale Q w s) :
    QuantileScale Q (fun n y => max (z n y) (w n y)) (fun n => max (r n) (s n)) := by
  refine ⟨h.pos.mono fun n hn => hn.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro ε hε
    obtain ⟨a, ha, hh⟩ := h.lower ε hε
    obtain ⟨b, hb, hg⟩ := g.lower ε hε
    refine ⟨min a b, lt_min ha hb, ?_⟩
    filter_upwards [h.pos, g.pos, hh, hg] with n hr hs hn hm
    rcases le_total (s n) (r n) with he|he
    · rw [max_eq_left he]
      refine le_trans ((Q n).chance_mono ?_) hn
      intro y hy
      exact (max_le_iff.mp hy).1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
    rw [max_eq_right he]
    refine le_trans ((Q n).chance_mono ?_) hm
    intro y hy
    exact (max_le_iff.mp hy).2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le)
  intro ε hε
  obtain ⟨a, ha, hh⟩ := h.upper _ (half_pos hε)
  obtain ⟨b, hb, hg⟩ := g.upper _ (half_pos hε)
  have hp := ha.trans_le (le_max_left a b)
  refine ⟨max a b, hp, ?_⟩
  filter_upwards [h.pos, g.pos, hh, hg] with n hr hs hn hm
  refine le_trans ((Q n).chance_mono ?_) (((Q n).chance_or _ _).trans
    ((add_le_add hn hm).trans_eq (add_halves _)))
  intro y hy
  rcases le_max_iff.mp hy with ht|ht
  · exact Or.inl ((mul_le_mul (le_max_left _ _) (le_max_left _ _) hr.le hp.le).trans ht)
  exact Or.inr ((mul_le_mul (le_max_right _ _) (le_max_right _ _) hs.le hp.le).trans ht)

end Rati.Learning.ProbDist
