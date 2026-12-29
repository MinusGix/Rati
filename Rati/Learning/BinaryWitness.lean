/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryInterval

/-!
# Recovering the unobserved bit stream at a finite rate

At an extreme bias the information fraction is just the chance
that a reading certifies the rare bit. It supplies exactly the
nonnegative score required by the general boundary theorem.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

variable {A Θ : Type*} [Fintype A] (K : Channel Bool A ℝ)
    {U : Channel Θ Bool ℝ} {a b c : ℝ} {M N : ℕ → ℕ}

open Classical in
/-- Conditional probability of an unambiguous reading when the bit is j. -/
def certified (j : Bool) := ∑ i, if K (!j) i = 0 then K j i else 0

theorem certified_nonneg (j : Bool) : 0 ≤ certified K j := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact (K j).nonneg i
  exact le_rfl

theorem certified_zero (j : Bool) :
    certified K j = 0 ↔ ∀ i, K (!j) i = 0 → K j i = 0 := by
  classical
  unfold certified
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp
  intro i _
  split
  · exact (K j).nonneg i
  exact le_rfl

theorem certified_eq (j : Bool) :
    certified K j = 1 - ∑ i, K (!j) i * K j i / K (!j) i := by
  rw [← (K j).sum_eq_one,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : K (!j) i = 0
  · simp [he]
  simp [he,mul_div_cancel_left₀ _ he]

theorem fraction_zero : fraction K 0 = certified K true := by
  simp [fraction,certified_eq,row]

theorem fraction_one : fraction K 1 = certified K false := by
  simp [fraction,certified_eq,row,mul_comm]

theorem certificate_table (U : Channel Θ Bool ℝ) (j : Bool) (hc : 0 ≤ c)
    (h : 1 ≤ c * certified K j) : Table (K.comp U) U j c := by
  classical
  have hp := pos_of_mul_pos_right (one_pos.trans_le h) hc
  let f (i : A) : ℝ := if K (!j) i = 0 then 1 / certified K j else 0
  refine ⟨f,fun i => ?_,fun x => ?_⟩
  · unfold f
    split
    · exact ⟨(one_div_pos.mpr hp).le,(div_le_iff₀ hp).mpr h⟩
    exact ⟨le_rfl,hc⟩
  have hh : (K j).expect f = 1 := by
    refine Eq.trans ?_ (div_self hp.ne')
    rw [show certified K j / certified K j =
        (∑ i, if K (!j) i = 0 then K j i else 0) / certified K j from rfl,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : K (!j) i = 0 <;> simp [f, he, div_eq_mul_inv]
  have hz : (K (!j)).expect f = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases he : K (!j) i = 0 <;> simp [f, he]
  change ((U x).bind K.kernel).expect f = _
  rw [expect_bind]
  cases j <;> simp only [Bool.not_true,Bool.not_false] at hh hz ⊢ <;>
    rw [expect,Fintype.sum_bool] <;> simp [hh,hz]

variable {K}

theorem BiasRange.boundary (h : BiasRange U a b) (hc : 0 ≤ c)
    (he : 1 ≤ c * min (fraction K a) (fraction K b)) :
    Boundary (K.comp U) U c := by
  intro j
  cases j
  · rcases h.hi.eq_or_lt with h₁ | h₁
    · right
      apply certificate_table K U _ hc
      have hb := he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)
      rwa [h₁,fraction_one] at hb
    left
    exact ⟨1-b,sub_pos.mpr h₁,fun x => by rw [complement]; exact sub_le_sub_left (h.inside x).2 _⟩
  rcases h.lo.eq_or_lt with h₀ | h₀
  · right
    apply certificate_table K U _ hc
    have ha := he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc)
    rwa [← h₀,fraction_zero] at ha
  exact Or.inl ⟨a,h₀,fun x => (h.inside x).1⟩

/-- The limiting input count per requested bit is the reciprocal
of the smaller of two numbers, even for oscillating counts. -/
theorem BiasRange.sharp (h : BiasRange U a b)
    (hp : 0 < min (fraction K a) (fraction K b)) (hn : Tendsto N atTop atTop) :
    Vanishing (K.comp U) U M N ↔
      AtLeast M N (1 / min (fraction K a) (fraction K b)) := by
  constructor
  · intro hv
    exact hv.atLeast (h.affine K) hn fun c hc hcmp =>
      (div_le_iff₀ hp).mpr ((h.comparison_iff hc).mp hcmp)
  have := h.nonempty
  have he := (div_le_iff₀ hp).mp (le_refl (1/min (fraction K a) (fraction K b)))
  have hc := (one_div_pos.mpr hp).le
  exact (h.boundary hc he).sufficient (h.affine K) ((h.comparison_iff hc).mpr he) hc hn

end Rati.Learning.SampleConversion.BinarySource
