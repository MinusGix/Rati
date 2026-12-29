/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAuditWitness

/-!
# Sharp price of an excess in the five-action test

The same family attains both regimes. Bound individual simulator
probabilities using zeros in the observation table. Then use two
other events to force the two different lower bounds.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit.Witness
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

variable (n : Noise) {t : ℝ} (a : t ∈ Icc 0 (limit n))

theorem necessary {ε : ℝ} (h : (bitChannel n).Simulates (experiment n a) ε) :
    factor n * t ≤ ε := by
  obtain ⟨G, e⟩ := h
  let L := G.comp (bitChannel n)
  let M := fun j => (G false j + G true j) / 2
  have off (i : Bool) (j) : L (i, !i) j = M j := by
    cases i <;> simp [L, comp_apply, bit_true, bit_false, announce, M] <;> ring
  have plus (j) : L (true, true) j ≤ (2 - ratio n) * M j := by
    have p := mul_nonneg (sub_nonneg.mpr (ratio_mem n).2.le) ((G false).nonneg j)
    simp only [ratio] at p
    simp [L, comp_apply, bit_true, bit_false, announce, M, ratio]
    linarith only [p]
  have minus (j) : ratio n * M j ≤ L (false, false) j := by
    have p := mul_nonneg (sub_nonneg.mpr (ratio_mem n).2.le) ((G false).nonneg j)
    simp only [ratio] at p
    simp [L, comp_apply, bit_true, bit_false, announce, M, ratio]
    linarith only [p]
  have lo (x : State) (S : Finset (Fin 4)) :
      (∑ j ∈ S, row n t x j) - ∑ j ∈ S, L x j ≤ ε :=
    (event_sub_le_tvDist (experiment n a x) (L x) S).trans (e x)
  have hi (x : State) (j : Fin 4) : L x j - row n t x j ≤ ε := by
    have v := event_sub_le_tvDist (L x) (experiment n a x) {j}
    rw [tvDist_symm, Finset.sum_singleton, Finset.sum_singleton] at v
    exact v.trans (e x)
  have z : M 0 ≤ ε := by
    rw [← off false]
    exact (sub_zero _).symm.trans_le (hi (false, true) 0)
  have u : M 1 ≤ ε := by
    have d := hi (true, false) 1
    rw [← off true]
    exact (sub_zero _).symm.trans_le d
  have v : ratio n * M 3 ≤ ε :=
    (minus 3).trans ((sub_zero _).symm.trans_le (hi (false, false) 3))
  have b := ratio_mem n
  rw [factor, max_mul_of_nonneg _ _ a.1]
  apply max_le
  · have w := lo (true, true) {0, 1}
    norm_num [row] at w
    rw [first, div_mul_eq_mul_div, div_le_iff₀
      (by linarith only [b.2] : 0 < 1 + 2 * (2 - ratio n))]
    have p : 0 ≤ 2 - ratio n := by linarith only [b.2]
    linarith only [w, plus 0, plus 1, mul_le_mul_of_nonneg_left z p,
      mul_le_mul_of_nonneg_left u p]
  · have w := lo (false, true) {1, 3}
    norm_num [row] at w
    have q : 3 * t ≤ 2 * ε + M 3 := by
      have d : L (false, true) 1 = M 1 := off false 1
      have r : L (false, true) 3 = M 3 := off false 3
      linarith only [w, d, r, u]
    rw [second, div_mul_eq_mul_div, div_le_iff₀
      (by linarith only [b.1] : 0 < 1 + 2 * ratio n)]
    linarith only [v, mul_le_mul_of_nonneg_left q b.1.le]

theorem equality :
    (experiment n a).bayesValue (prior n) (test n) - base n = t * (n.p / 2) ∧
      (bitChannel n).deficiency (experiment n a) = factor n * t := by
  have l := necessary n a (best_simulation (bitChannel n) (experiment n a)).1
  have u := power n (experiment n a)
  have d := mul_le_mul_of_nonneg_left (score n a) (scale_pos n).le
  have k : scale n * (t * (n.p / 2)) = factor n * t := by
    have p := n.pos
    unfold scale
    field_simp
  refine ⟨le_antisymm (score n a) ?_, le_antisymm (u.trans (d.trans_eq k)) l⟩
  exact le_of_mul_le_mul_left (k.trans_le (l.trans u)) (scale_pos n)

/-- The slope is attained on an interval all the way down to zero. -/
theorem sharp {x : ℝ} (p : x ∈ Icc 0 (limit n * (n.p / 2))) :
    ∃ K : Channel State (Fin 4) ℝ,
      K.bayesValue (prior n) (test n) - base n = x ∧
      (bitChannel n).deficiency K = scale n * x := by
  have q := half_pos n.pos
  have d := Iff.mpr (div_le_iff₀ q) p.2
  let l := (show x / (n.p / 2) ∈ Icc 0 (limit n) from ⟨div_nonneg p.1 q.le, d⟩)
  refine ⟨experiment n l, (equality n l).1.trans (div_mul_cancel₀ _ q.ne'), ?_⟩
  rw [(equality n l).2, scale, div_mul_eq_mul_div, mul_div_assoc]

end Rati.Condensation.NoisyParity.Words.Public.Audit.Witness
