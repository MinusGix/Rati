/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReserve

/-!
# The cheapest mask for an initial interval of a grid

When the requested probabilities stop at or before one half, the
unused mass can all go on one idle outcome. The same construction
simultaneously minimizes entropy and alphabet size.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.EventGrid.Initial
open Real Set

variable {U : Type} [Fintype U] {μ : Law U} {N m : ℕ}

/-- After the first deletion count the remaining grid units from m. -/
theorem tail_bound (h : Initial μ N m) (small : 2 * m ≤ N) :
    μ.TailBound (prepend 1 (fun k => ((m / 2^k : ℕ) : ℝ) / N)) := by
  refine tail_of_events rfl ?_ ?_
  · rintro (_|k) <;> simp only [prepend] <;> positivity
  rintro (_|k)
  · simp only [prepend,pow_zero,Nat.div_one]
    refine ⟨_,h _ le_rfl,le_rfl,?_⟩
    rw [← add_div,← Nat.cast_add]
    exact (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (show m+m ≤ N by omega)) (Nat.cast_nonneg N)).trans (div_self_le_one _)
  simp only [prepend,pow_succ,← Nat.div_div_eq_div_mul]
  exact ⟨_,h _ ((Nat.div_le_self _ 2).trans (Nat.div_le_self m _)),le_rfl,half_units _ _⟩

theorem card (h : Initial μ N m) (pos : 0 < N) (small : 2 * m ≤ N)
    {k : ℕ} (c : Fintype.card U ≤ k + 1) : m < 2 ^ k := by
  by_contra! le
  have a : 0 < m / 2^k := Nat.div_pos le (by positivity)
  exact c.not_gt ((h.tail_bound small).card (k := k+1) (by rw [prepend]; positivity))

theorem entropy (h : Initial μ N m) (pos : 0 < N) (small : 2 * m ≤ N) :
    binEntropy (m / (N : ℝ)) + m / (N : ℝ) * cost m negMulLog ≤ μ.H id := by
  obtain ⟨stop,shift⟩ := halves_certificate m pos negMulLog_zero
  have k := tail_entropy (h.tail_bound small) _ stop shift
  rw [pow_zero,Nat.div_one,scaled] at k
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith only [k]

/-- The minimum over all finite laws. Extra event probabilities
are allowed and cannot improve either resource. -/
theorem optimal (pos : 0 < N) (small : 2 * m ≤ N) :
    ∃ (A : Type) (_ : Fintype A) (α : Law A), Initial α N m ∧
      (∀ k : ℕ, Fintype.card A ≤ k + 1 ↔ m < 2 ^ k) ∧
      α.H id = binEntropy (m / (N : ℝ)) + m / (N : ℝ) * cost m negMulLog ∧
      ∀ {U : Type} [Fintype U] (μ : Law U), Initial μ N m →
        Fintype.card A ≤ Fintype.card U ∧ α.H id ≤ μ.H id := by
  obtain ⟨A,_,α,g,c,e⟩ := exists_mask (show m < N by omega)
  refine ⟨A,inferInstance,α,g,fun k => ⟨g.card pos small,c k⟩,e,?_⟩
  intro U _ μ h
  have u : 0 < Fintype.card U := by
    apply (h.tail_bound small).card (k := 0)
    exact one_pos
  exact ⟨(c _ (h.card pos small (show Fintype.card U ≤ Fintype.card U - 1 + 1 by omega))).trans
    (by omega),e.trans_le (h.entropy pos small)⟩

end Rati.Condensation.NoisyParity.Masks.EventGrid.Initial
