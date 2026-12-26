/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMasks
import Rati.Condensation.ParityVector

/-!
# A rare disclosure beats the former constant optimum

The left reader already knows the shared bit. Knowing the right parity
strictly lowers its entropy.
If the bit's entropy fits within the reports' mutual information, the
joint excess is the maximum and drops by exactly that information gain.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader

variable (n : Noise) {q : ℝ}

theorem side_lt (pos : 0 < q) (one : q ≤ 1) :
    side n.p q < binEntropy (q / 2) := by
  have low : n.p * q < q / 2 := by linarith [mul_lt_mul_of_pos_right n.small pos]
  have hi : (1 - n.p) * q ≤ 1 := by linarith [mul_pos n.pos pos]
  have h := Converse.concentrate_lt (mul_pos n.pos pos).le hi low (by linarith)
    (y := q / 2) (by ring)
  unfold side
  linarith only [h]

/-- The two active costs agree when the flag entropy equals the report information. -/
theorem balance :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, binEntropy (q / 2) = log 2 - binEntropy n.p := by
  have info_pos : 0 < log 2 - binEntropy n.p := by
    have h := binEntropy_strictMonoOn ⟨n.pos.le, by linarith [n.small]⟩
      ⟨by norm_num, by norm_num⟩ n.small
    rw [one_div, binEntropy_two_inv] at h
    exact sub_pos.mpr h
  have info_lt : log 2 - binEntropy n.p < log 2 :=
    sub_lt_self _ (binEntropy_pos n.pos (by linarith [n.small]))
  obtain ⟨x, hx, eq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    binEntropy_continuous.continuousOn
    (show log 2 - binEntropy n.p ∈ Set.Ioo (binEntropy 0) (binEntropy 2⁻¹) by
      rw [binEntropy_zero, binEntropy_two_inv]
      exact ⟨info_pos, info_lt⟩)
  exact ⟨2 * x, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    by rwa [mul_div_cancel_left₀ _ two_ne_zero]⟩

theorem cost_lt (regime : log 2 - binEntropy n.p ≤ binEntropy n.p / 2)
    (pos : 0 < q) (one : q ≤ 1) (small : binEntropy (q / 2) ≤ log 2 - binEntropy n.p) :
    cost n.p q < n.target := by
  have strict := side_lt n pos one
  rw [cost, Noise.target, min_eq_right regime]
  exact max_lt (strict.trans_le small) (by linarith only [strict])

variable {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V)

/-- The concrete raw-private model decodes both reports and beats the
minimum for two fair binary masks. -/
def Improves (keep : U → Bool) : Prop :=
  Decodes (obs (U := U) (V := V)) (raw obs (flag keep)) ∧
    worst (law n μ ν) obs (raw obs (flag keep)) < n.target

theorem improves_iff (keep : U → Bool) :
    Improves n μ ν keep ↔ cost n.p (μ.mass keep true) < n.target := by
  rw [Improves, flag_cost, and_iff_right (raw_decodes _ _)]

/-- Any positive mask event of sufficiently small probability works. -/
theorem improves_of_small (regime : log 2 - binEntropy n.p ≤ binEntropy n.p / 2)
    (keep : U → Bool) (pos : 0 < μ.mass keep true)
    (small : binEntropy (μ.mass keep true / 2) ≤ log 2 - binEntropy n.p) :
    Improves n μ ν keep := by
  have one : μ.mass keep true ≤ 1 := by
    rw [← μ.p.sum_eq_one]
    exact Finset.sum_le_sum fun w _ => by split <;> simp [μ.p.nonneg]
  exact (improves_iff n μ ν keep).mpr (cost_lt n regime pos one small)

/-- A biased binary mask, specified by its probability of true. -/
def coin (q : ℝ) (pos : 0 < q) (lt : q < 1) : Law Bool where
  p := {
    prob := fun b => if b then q else 1 - q
    nonneg := fun b => by split <;> linarith
    sum_eq_one := by simp }
  pos := fun b => by
    change 0 < if b then q else 1 - q
    split <;> linarith

/-- Even two independent copies of the same binary mask can lower the optimum. -/
theorem binary_improvement (regime : log 2 - binEntropy n.p ≤ binEntropy n.p / 2) :
    ∃ m : Law Bool, Improves n m m id := by
  obtain ⟨q, hq, eq⟩ := balance n
  let m := coin q hq.1 hq.2
  refine ⟨m, (improves_iff n m m id).mpr ?_⟩
  rw [m.push_id true]
  exact cost_lt n regime hq.1 hq.2.le eq.le

open Classical in
def mark {A : Type} (a : A) (x : A) := decide (x = a)

theorem mark_mass (u : U) : μ.mass (mark u) true = μ.p u := by
  rw [Law.mass, Finset.sum_eq_single u]
  · simp [mark]
  · exact fun w _ ne => by simp [mark, ne]
  · simp

/-- A cardinality threshold works uniformly over the weights on both masks.
The right alphabet can even be a singleton. -/
theorem large_alphabet (regime : log 2 - binEntropy n.p ≤ binEntropy n.p / 2) :
    ∃ k : ℕ, ∀ {A B : Type} [Fintype A] [Fintype B] (α : Law A) (β : Law B),
      k ≤ Fintype.card A → ∃ u, Improves n α β (mark u) := by
  obtain ⟨q, hq, eq⟩ := balance n
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / q)
  refine ⟨k, fun {A B} _ _ α β large => ?_⟩
  have tiny : ∃ u, α.p u < q := by
    by_contra! ge
    have sum := Finset.sum_le_sum (s := Finset.univ) fun u _ => ge u
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, α.p.sum_eq_one] at sum
    exact ((div_lt_iff₀ hq.1).mp (hk.trans_le (by exact_mod_cast large :
      (k : ℝ) ≤ Fintype.card A))).not_ge sum
  obtain ⟨u, hu⟩ := tiny
  refine ⟨u, improves_of_small n α β regime _ ?_ ?_⟩
  · rw [mark_mass]
    exact α.pos u
  · rw [mark_mass, ← eq]
    exact binEntropy_strictMonoOn.monotoneOn ⟨by linarith [α.pos u], by linarith [hq.2]⟩
      ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by linarith)

end Rati.Condensation.NoisyParity.Masks
