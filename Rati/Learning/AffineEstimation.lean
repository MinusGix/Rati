/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AccumulatedExperiments
import Rati.Learning.SampleVariance
import Rati.Math.AffineWeights

/-! # Estimating an affine target from independent observations

Take one scalar score from each experiment. On a compact convex
family of mean vectors and answers, divergence of cumulative squared
mean differences suffices for uniform estimation. The estimator is
affine in the individual scores. Their variances must be uniformly
bounded, but their ranges and means may grow.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set Real
open scoped Topology

variable {Θ : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}

theorem weighted_mse {I : Type*} [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)] (p : ∀ i, ProbDist (Y i) ℝ)
    (t : ∀ i, Y i → ℝ) {C : ℝ}
    (hv : ∀ i, (p i).expect (fun y => (t i y - (p i).expect (t i)) ^ 2) ≤ C)
    (a : I → ℝ) (c b : ℝ) :
    (ProbDist.pi p).expect (fun w => ((∑ i, a i * t i (w i)) + c - b) ^ 2) ≤
      (∑ i, a i ^ 2) * C + ((∑ i, a i * (p i).expect (t i)) + c - b) ^ 2 := by
  let f := fun i y => a i * (t i y - (p i).expect (t i))
  let g := fun w : ∀ i, Y i => ∑ i, f i (w i)
  let u := (∑ i, a i * (p i).expect (t i)) + c - b
  have hz (i) : (p i).expect (f i) = 0 := by
    simp [f, ProbDist.expect_const_mul, ProbDist.expect_sub, ProbDist.expect_const]
  have hg : (ProbDist.pi p).expect g = 0 := by
    unfold g
    rw [ProbDist.expect_sum (ProbDist.pi p) (fun i w => f i (w i))]
    exact Finset.sum_eq_zero fun i _ => (ProbDist.expect_pi_eval p i (f i)).trans (hz i)
  have he (w : ∀ i, Y i) : (∑ i, a i * t i (w i)) + c - b = g w - -u := by
    simp only [g, f, u, mul_sub, Finset.sum_sub_distrib]
    ring
  simp_rw [he]
  rw [ProbDist.centered_second, hg, zero_sub, neg_neg,
    show (ProbDist.pi p).expect (fun w => g w ^ 2) = _ from ProbDist.expect_pi_sum_sq p f hz]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  apply add_le_add_left
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [f, mul_pow, ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (sq_nonneg _)

variable [TopologicalSpace Θ] [CompactSpace Θ] {F : Θ → ℝ}
    {m : ℕ → Θ → ℝ}

theorem uniform_gap (hm : ∀ i, Continuous (m i)) (hf : Continuous F)
    (hd : ∀ x y, F x ≠ F y → ¬ Summable (fun i => (m i x - m i y) ^ 2))
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ x y, (∑ i ∈ Finset.range n, (m i x - m i y) ^ 2) ≤ B →
      |F x - F y| < ε := by
  let K := {p : Θ × Θ | ε ≤ |F p.1 - F p.2|}
  have hk : IsCompact K := (isClosed_le continuous_const
    (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs)).isCompact
  let U := fun n => {p : Θ × Θ | B < ∑ i ∈ Finset.range n, (m i p.1 - m i p.2) ^ 2}
  have hu (n) : IsOpen (U n) :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun i _ =>
      (((hm i).comp continuous_fst).sub ((hm i).comp continuous_snd)).pow 2)
  have hsub : K ⊆ ⋃ n, U n := by
    intro p hp
    have he : F p.1 ≠ F p.2 := sub_ne_zero.mp (abs_pos.mp (hε.trans_le hp))
    have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun i => sq_nonneg _)).mp (hd _ _ he)
    exact mem_iUnion.mpr (ht.eventually (eventually_gt_atTop B)).exists
  have hmono : Monotone U := by
    intro i j hij p hp
    change B < ∑ l ∈ Finset.range j, (m l p.1 - m l p.2) ^ 2
    exact lt_of_lt_of_le hp (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hij) fun _ _ _ => sq_nonneg _)
  obtain ⟨n, hn⟩ := hk.elim_directed_cover U hu hsub hmono.directed_le
  filter_upwards [eventually_ge_atTop n] with j hj x y h
  exact lt_of_not_ge fun he => (show (x, y) ∈ U j from hmono hj (hn he)).not_ge h

variable [Nonempty Θ] {C : ℝ} {t : Rule A ℝ}

/-- At precision ε one affine report has squared coefficient
norm at most ε², uniform bias below ε, and risk at most (1+C)ε². -/
theorem accumulated_mse (hC : 0 ≤ C) (ht : ∀ i x, (P i x).expect (t i) = m i x)
    (hv : ∀ i x, (P i x).expect (fun y => (t i y - m i x) ^ 2) ≤ C)
    (hm : ∀ i, Continuous (m i)) (hf : Continuous F)
    (hc : ∀ x y : Θ, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ∃ z, F z = u * F x + v * F y ∧ ∀ i, m i z = u * m i x + v * m i y)
    (hd : ∀ x y, F x ≠ F y → ¬ Summable (fun i => (m i x - m i y) ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ a : Fin n → ℝ, ∃ c : ℝ, (∑ i, a i ^ 2) ≤ ε ^ 2 ∧ ∀ x,
      |(∑ i, a i * m i.val x) + c - F x| < ε ∧
      (accumulated P n x).expect
        (fun w => ((∑ i, a i * t i.val (w i)) + c - F x) ^ 2) ≤ ε ^ 2 * (C + 1) := by
  filter_upwards [uniform_gap hm hf hd (mul_pos two_pos hε) 4] with n hn
  obtain ⟨a, c, ha, hb⟩ := Math.ScalarRecovery.small_weights (I := Fin n)
    (fun i => hm i.val) hf (fun x y u v hu hv' he => by
      obtain ⟨z, hz, hz'⟩ := hc x y u v hu hv' he
      exact ⟨z, hz, fun i => hz' i.val⟩) hε (fun x y h => by
        rw [Fin.sum_univ_eq_sum_range (fun i => (m i x - m i y) ^ 2)] at h
        exact hn x y h)
  refine ⟨a, c, ha, fun x => ⟨hb x, ?_⟩⟩
  have hu := weighted_mse (Y := fun i : Fin n => A i.val)
    (fun i => P i.val x) (fun i => t i.val)
    (fun i => by rw [ht]; exact hv i.val x) a c (F x)
  simp only [ht] at hu
  rw [mul_add, mul_one]
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right ha hC)
    (sq_le_sq.mpr (le_trans (hb x).le (le_abs_self _))))

theorem estimable_accumulated (hC : 0 ≤ C) (ht : ∀ i x, (P i x).expect (t i) = m i x)
    (hv : ∀ i x, (P i x).expect (fun y => (t i y - m i x) ^ 2) ≤ C)
    (hm : ∀ i, Continuous (m i)) (hf : Continuous F)
    (hc : ∀ x y : Θ, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ∃ z, F z = u * F x + v * F y ∧ ∀ i, m i z = u * m i x + v * m i y)
    (hd : ∀ x y, F x ≠ F y → ¬ Summable (fun i => (m i x - m i y) ^ 2)) :
    ∃ a : (n : ℕ) → Fin n → ℝ, ∃ c : ℕ → ℝ, Uniform (accumulated P) F
      (fun n w => (∑ i, a n i * t i.val (w i)) + c n) := by
  let f (n : ℕ) (p : (Fin n → ℝ) × ℝ) (w : History A n) :=
    (∑ i, p.1 i * t i.val (w i)) + p.2
  suffices ∃ p : (n : ℕ) → (Fin n → ℝ) × ℝ, Uniform (accumulated P) F (fun n => f n (p n)) from
    this.elim fun p hp => ⟨fun n => (p n).1, fun n => (p n).2, hp⟩
  apply uniform_select f
  intro ε hε
  have hp : 0 < ε * ε ^ 2 / (C + 1) := by positivity
  filter_upwards [accumulated_mse hC ht hv hm hf hc hd (sqrt_pos.mpr hp)] with n hn
  obtain ⟨a, c, _, he⟩ := hn
  refine ⟨(a, c), fun x => ?_⟩
  have hh := (he x).2
  rw [sq_sqrt hp.le, div_mul_cancel₀ _ (by positivity)] at hh
  simp only [Real.dist_eq]
  exact le_of_mul_le_mul_right (((accumulated P n x).chance_sq
    (fun w => f n (a, c) w - F x) hε).trans hh) (sq_pos_of_pos hε)

end Rati.Learning.Experiments
