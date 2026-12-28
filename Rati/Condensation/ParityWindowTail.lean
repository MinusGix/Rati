/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWindowGaps

/-!
# Dyadic mass bounds for approximate interval coverage

After removing one atom at least t − δ mass must remain.
Each further deletion halves the target, with the *same* absolute
slack δ at every depth.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open EventGrid

variable {U : Type} [Fintype U] {μ : Law U} {δ t : ℝ} {k : ℕ}

/-- Residual mass after the idle outcome and k further deletions. -/
def residual (t δ : ℝ) (k : ℕ) := max 0 (t / 2 ^ k - δ)

/-- Only the dyadic targets matter to this bound. -/
theorem dyadic_tail (ht : t ≤ 1 / 2)
    (test : ∀ j : ℕ, ∃ y, Weak.HasEvent μ y ∧ y ≤ t / 2^j ∧ t / 2^j - y ≤ δ) :
    μ.TailBound (prepend 1 (residual t δ)) := by
  have pay (j : ℕ) : ∃ y, Weak.HasEvent μ y ∧ residual t δ j ≤ y ∧ y ≤ t / 2^j := by
    obtain ⟨y,e,b,g⟩ := test j
    exact ⟨y,e,max_le (event_bounds e).1 (by linarith only [g]),b⟩
  refine tail_of_events rfl ?_ ?_
  · rintro (_|j)
    · exact one_pos.le
    exact le_max_left _ _
  rintro (_|j)
  · obtain ⟨y,e,a,b⟩ := pay 0
    simp only [pow_zero,div_one] at b
    exact ⟨y,e,a,show y + residual t δ 0 ≤ 1 by linarith only [a,b,ht]⟩
  by_cases stop : t / 2^(j+1) ≤ δ
  · refine ⟨_,Weak.HasEvent.empty _,?_,?_⟩
    · exact max_le le_rfl (sub_nonpos.mpr stop)
    rw [prepend,prepend,residual,max_eq_left (sub_nonpos.mpr stop),zero_add]
    exact le_max_left _ _
  obtain ⟨y,e,a,b⟩ := pay (j+1)
  refine ⟨y,e,a,?_⟩
  rw [prepend,prepend,residual,max_eq_right (sub_nonneg.mpr (not_le.mp stop).le)]
  refine le_trans ?_ (le_max_right _ _)
  rw [pow_succ,← div_div] at b ⊢
  linarith only [b]

theorem Window.tail_bound (h : Window μ t δ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    μ.TailBound (prepend 1 (residual t δ)) := by
  refine dyadic_tail ht.2 ?_
  intro j
  obtain ⟨y,hy,e,k⟩ := h (t/2^j) ⟨div_nonneg ht.1 (by positivity),
    div_le_self ht.1 (one_le_pow₀ (by norm_num))⟩
  exact ⟨y,e,hy.2,k⟩

/-- A law with at most k+1 outcomes must miss by at least t/2^k. -/
theorem Window.shortfall (h : Window μ t δ) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (c : Fintype.card U ≤ k + 1) : t / 2 ^ k ≤ δ := by
  by_contra! lt
  exact c.not_gt ((h.tail_bound ht).card (k := k+1)
    ((sub_pos.mpr lt).trans_le (le_max_right _ _)))

end Rati.Condensation.NoisyParity.Masks.Stability
