/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportRounding

/-!
# Sharp grid and link budgets for the sum of two moments

One common question with probabilities on a grid of size M succeeds
precisely when M times the attenuation is asymptotically at least
one and the second order has enough total strength. These conditions
are necessary even pointwise. The rounded table works uniformly.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N M : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {Q : ℕ → Question} {R : Rule (fun i => Fin (N i) → Y i) ℝ}

/-- The grid condition is exactly realizability by a private uniform
seed, reused only to choose this person's single answer. -/
theorem grid_iff_seed {m : ℕ} [NeZero m] {q : Question} :
    Grid m q ↔ ∃ b : Row 2 → Fin m → Bool,
      ∀ w, q w = (ProbDist.uniform (R := ℝ)).map (b w) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · intro h
    choose k hk using h
    refine ⟨fun w j => decide (j.val < k w), fun w => prob_ext ?_⟩
    have he : k w ≤ m := by
      have hu : (k w : ℝ) ≤ m :=
        (hk w).symm.trans_le (mul_le_of_le_one_right hm.le ((q w).le_one true))
      exact_mod_cast hu
    have hf : (Finset.range m).filter (fun i => i < k w) = Finset.range (k w) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_iff_right_of_imp fun hi => hi.trans_le he
    simp only [ProbDist.map_apply, decide_eq_true_eq, ProbDist.uniform_apply, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k w then (m : ℝ)⁻¹ else 0),
      ← Finset.sum_filter, hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hk w]
    field_simp
  rintro ⟨b, hb⟩ w
  refine ⟨(Finset.univ.filter fun i => b w i = true).card, ?_⟩
  rw [hb, ProbDist.map_apply, ← Finset.sum_filter]
  simp only [ProbDist.uniform_apply, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  field_simp

open Rounding

theorem rounding_error {m : ℕ} (hm : 0 < m) {z : ℝ} (hz : 0 < z) (μ : Population) :
    |(yes (Rounding.ask hm z) z μ true - base m z) / Rounding.scale m z - combined μ| ≤
      3 * z ^ 2 + (1 - min 1 (m * z)) + z := by
  have hu : |scaledMoment z 2 μ| ≤ 1 := by
    have hl := linked_bound hz 2 μ
    rw [linked_scaled hz.ne', abs_mul, abs_of_pos (by positivity : 0 < z ^ 2)] at hl
    exact le_of_mul_le_mul_right (hl.trans_eq (one_mul _).symm) (by positivity)
  have h : |factor m z * scaledMoment z 2 μ - scaledMoment z 2 μ| ≤ 1 - factor m z := by
    rw [← sub_one_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr (factor_le hm hz)), neg_sub]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (factor_le hm hz)) hu
  have h₁ := scaled_bias hz 1 μ
  have h₂ := scaled_bias hz 2 μ
  norm_num at h₁ h₂
  rw [probability_eq hm hz, combined, add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add h₁ (abs_sub_le _ (scaledMoment z 2 μ) _)).trans
  linarith only [h, h₂, factor_ge hm hz]

theorem rounded_suffices (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i)
    (hp : Precise M d) (he : LinkEnough (design N d) L 2) :
    Estimable (changing L d (fun i => Rounding.ask (hm i) (d i))) combined := by
  have hd : Tendsto d atTop (𝓝 0) := hs.limit
  have ha : Tendsto (fun i => Rounding.scale (M i) (d i)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hd.div_const 2)
    · filter_upwards [hs.positive] with i hi
      change 0 < d i at hi
      unfold Rounding.scale
      positivity
    exact hs.positive.mono fun i hi => Rounding.scale_le (hm i) hi
  have hb : Tendsto (fun i => 3 * d i ^ 2 + (1 - min 1 (M i * d i)) + d i) atTop (𝓝 0) := by
    unfold Precise at hp
    simpa using (((hd.pow 2).const_mul 3).add (hp.const_sub 1)).add hd
  refine ⟨_, estimate_scaled (L := L) (p := fun i => yes (Rounding.ask (hm i) (d i)) (d i))
    (b := fun i => base (M i) (d i)) ha hb ?_
    (hs.positive.mono fun i hi => rounding_error (hm i) hi)⟩
  refine tendsto_atTop_mono' _ ?_
    ((budget_iff.mp he).2.atTop_div_const (by norm_num : (0 : ℝ) < 4 ^ 2))
  filter_upwards [hs.positive, hd.eventually_le_const zero_lt_one] with i hi hi'
  rw [mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Rounding.scale_ge (hm i) hi hi') _) (total_nonneg _)

theorem grid_iff (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i) :
    (∃ Q : ℕ → Question, (∀ i, Grid (M i) (Q i)) ∧
      ∃ R, Consistent (changing L d Q) combined R) ↔
      Precise M d ∧ LinkEnough (design N d) L 2 := by
  constructor
  · rintro ⟨Q, hQ, R, h⟩
    have hc : OneQuestion L (design N d).individual combined := ⟨Q, R, h⟩
    exact ⟨necessary_precision hs hm hQ h, combined_needs_second hs hc.adaptive⟩
  rintro ⟨hp, he⟩
  obtain ⟨R, h⟩ := rounded_suffices hs hm hp he
  exact ⟨_, fun i => grid (hm i) (d i), R, h.consistent⟩

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
