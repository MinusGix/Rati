/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ClassifierError

/-!
# A simultaneous frequency bound at doubling times

Spend `δ / ((j+1)(j+2))` at the check on `2^j` observations.
Only a logarithm of the check index enters the numerator of the
squared radius.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

namespace Dyadic

variable {δ : ℝ}

/-- The charge for the check at sample size `2^j`. -/
def budget (δ : ℝ) (j : ℕ) := δ / (((j : ℝ) + 1) * (j + 2))

theorem hasSum_budget (hδ : 0 ≤ δ) : HasSum (budget δ) δ := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold budget; positivity) δ).mpr
  let t (i : ℕ) : ℝ := δ / ((i : ℝ) + 1)
  have he (i : ℕ) : budget δ i = t i - t (i+1) := by
    unfold budget t
    rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    field_simp
    ring
  simp_rw [he,Finset.sum_range_sub']
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t,div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul δ
  simpa [t] using (tendsto_const_nhds (x := t 0)).sub ht

variable (E : Type*) [Fintype E]

/-- Simultaneous tolerance for the maximum frequency error. -/
def radius (δ : ℝ) (j : ℕ) :=
  2 * Real.sqrt (Real.log (Fintype.card E * 2 * ((j : ℝ) + 1) * (j + 2) / δ) / 2^j)

theorem tendsto_radius (hδ : 0 < δ) : Tendsto (radius E δ) atTop (𝓝 0) := by
  let c := (Fintype.card E : ℝ) * 2 / δ
  let b (j : ℕ) := c * (((j : ℝ)+1)*(j+2))
  have hb : Tendsto (fun j => b j / 2^j) atTop (𝓝 0) := by
    have hp (k : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt k
      (show (1 : ℝ) < 2 by norm_num)
    have ht := (((hp 2).add ((hp 1).const_mul 3)).add ((hp 0).const_mul 2)).const_mul c
    simp only [mul_zero,add_zero] at ht
    exact ht.congr' (Eventually.of_forall fun j => by unfold b; ring)
  have hu : Tendsto (fun j => 2 * Real.sqrt (b j / 2^j)) atTop (𝓝 0) := by
    simpa using hb.sqrt.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => by unfold radius; positivity) ?_
  intro j
  dsimp only [radius]
  gcongr
  rw [show Fintype.card E * 2 * ((j : ℝ) + 1) * (j + 2) / δ = b j by unfold b c; ring]
  have hn : 0 ≤ b j := by unfold b c; positivity
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz,Real.log_zero]
  exact (Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)

variable {E} (p : ProbDist E ℝ)

private theorem log_argument (p : ProbDist E ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (j : ℕ) :
    1 < Fintype.card E * 2 * ((j : ℝ) + 1) * (j + 2) / δ := by
  have hc : (1 : ℝ) ≤ Fintype.card E := by
    simpa [p.sum_eq_one] using Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => p.le_one e)
  rw [lt_div_iff₀ hδ.1,one_mul]
  apply hδ.2.trans_lt
  calc
    (1 : ℝ) < 1 * 2 * 1 * 2 := by norm_num
    _ ≤ _ := by gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) j]

include p in
theorem radius_pos (hδ : δ ∈ Ioc (0 : ℝ) 1) (j : ℕ) : 0 < radius E δ j := by
  have hl := Real.log_pos (log_argument p hδ j)
  unfold radius
  positivity

include p in
theorem charge (hδ : δ ∈ Ioc (0 : ℝ) 1) (j : ℕ) :
    errorBound E (2^j) (radius E δ j) = budget δ j := by
  let b : ℝ := Fintype.card E * 2 * ((j : ℝ) + 1) * (j + 2) / δ
  have hb : 1 < b := log_argument p hδ j
  have he : -((↑((2 : ℕ)^j)) : ℝ) * (radius E δ j)^2 / 4 = -Real.log b := by
    change -((↑((2 : ℕ)^j)) : ℝ) * (2 * Real.sqrt (Real.log b / 2^j))^2 / 4 = _
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow,Real.sq_sqrt
      (div_nonneg (Real.log_pos hb).le (by positivity))]
    field_simp
    ring
  rw [errorBound,he,Real.exp_neg,Real.exp_log (zero_lt_one.trans hb)]
  have hc : (Fintype.card E : ℝ) ≠ 0 := by
    intro h
    exact (zero_lt_one.trans hb).ne (show 0 = b by simp [b,h])
  have hd := hδ.1
  unfold budget b
  field_simp

theorem at_check (hδ : δ ∈ Ioc (0 : ℝ) 1) (j : ℕ) :
    (p.iid (2^j)).chance (fun w =>
      radius E δ j ≤ dist (ProbDist.empirical w).prob p.prob) ≤ budget δ j := by
  by_cases h : radius E δ j ≤ 1
  · rw [← charge p hδ j]
    exact p.empirical_tail _ ⟨radius_pos p hδ j,h⟩
  rw [ProbDist.chance_zero]
  · have hd := hδ.1
    unfold budget
    positivity
  intro w hw
  refine h (hw.trans ((dist_pi_le_iff zero_le_one).mpr ?_))
  intro e
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (p.nonneg e)).trans ((ProbDist.empirical w).le_one e),
      (sub_le_self _ ((ProbDist.empirical w).nonneg e)).trans (p.le_one e)⟩

end Dyadic

end Rati.Learning.Classification
