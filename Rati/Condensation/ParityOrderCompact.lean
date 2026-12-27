/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderAtom
import Rati.Condensation.ParityOrderDefect
import Rati.Condensation.ConditionalPeak

/-!
# Uniform stability of the two posterior information bounds

Compactness is needed only on four-cell posteriors. No bound is
imposed on the public alphabet, the source extension or the masks.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}

/-- A continuous test strictly negative on a compact zero set
is bounded above by a fixed multiple of the nonnegative cost. -/
theorem compact_comparison {X : Type} [TopologicalSpace X] {s : Set X}
    {f g : X → ℝ} (c : IsCompact s) (u : Continuous f) (v : Continuous g)
    (l : ∀ x ∈ s, 0 ≤ f x) (e : ∀ x ∈ s, f x = 0 → g x < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, g x ≤ C * f x := by
  let t := s ∩ {x | 0 ≤ g x}
  have h : IsCompact t := c.inter_right (isClosed_le continuous_const v)
  by_cases a : t.Nonempty
  · obtain ⟨i,m,d⟩ := h.exists_isMinOn a u.continuousOn
    obtain ⟨j,q,b⟩ := h.exists_isMaxOn a v.continuousOn
    have k : 0 < f i := (l i m.1).lt_of_ne fun z => (e i m.1 z.symm).not_ge m.2
    let C := (g j + 1) / f i
    have p : 0 < C := div_pos (add_pos_of_nonneg_of_pos q.2 zero_lt_one) k
    refine ⟨C,p,fun x y => ?_⟩
    by_cases r : 0 ≤ g x
    · have w : x ∈ t := ⟨y,r⟩
      refine (b w).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (d w) p.le))
      rw [show C * f i = g j + 1 from div_mul_cancel₀ _ k.ne']
      exact le_add_of_nonneg_right zero_le_one
    exact (le_of_not_ge r).trans (mul_nonneg p.le (l x y))
  exact ⟨1,zero_lt_one,fun x y => (le_of_not_ge fun z => a ⟨x,y,z⟩).trans
    (mul_nonneg zero_le_one (l x y))⟩

theorem comparison {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Seed.weights State,
      common p - ε ≤ mean (square p) q + C * defect p q ∧
      common p - ε + margin p ≤ Local.peak (square p) q + C * defect p q := by
  let g := fun q => max (common p - ε - mean (square p) q)
    (common p - ε + margin p - Local.peak (square p) q)
  have y : Continuous g := (continuous_const.sub (mean_continuous _)).max
    (continuous_const.sub (peak_continuous _))
  have h (q) (w : q ∈ Seed.weights State) (a : defect p q = 0) : g q < 0 := by
    obtain ⟨i,rfl⟩ := (defect_zero p w).2.mp a
    unfold g
    rw [raised_mean]
    exact max_lt (by linarith only [e]) (by linarith only [e,margin_lt p i])
  obtain ⟨C,c,b⟩ := compact_comparison (Seed.weights_compact _) (continuous_defect p) y
    (fun _ w => (defect_zero p w).1) h
  refine ⟨C,c,fun q w => ?_⟩
  obtain ⟨m,l⟩ := max_le_iff.mp (b q w)
  exact ⟨by linarith only [m],by linarith only [l]⟩

end Rati.Condensation.NoisyParity.Words.Order
