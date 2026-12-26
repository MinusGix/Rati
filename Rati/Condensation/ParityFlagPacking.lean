/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCollisionRow
import Rati.Condensation.ParityVector

/-!
# Entropy remaining after the silent atom

Keep the silent mass fixed and pack the remaining mass under a common
cap. The estimate also applies if several labels tie for the largest
mass. A label above the cap instead leaves a binary entropy term for
events known to avoid it.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {S J : Type} {c t u v : ℝ}

private theorem below_cap (a : Finset S) (f : S → ℝ)
    (hf : ∀ i ∈ a, 0 ≤ f i) (hc : ∀ i ∈ a, f i ≤ c) :
    -(∑ i ∈ a, f i) * log c ≤ ∑ i ∈ a, negMulLog (f i) := by
  rw [neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i hi
  obtain z|p := (hf i hi).eq_or_lt
  · simp [← z]
  rw [negMulLog]
  linarith only [mul_le_mul_of_nonneg_left (log_le_log p (hc i hi)) p.le]

/-- A subprobability with total t and atoms bounded by c ≥ t/2 has
entropy at least that of the two atoms c and t-c. -/
theorem pack (a : Finset S) (f : S → ℝ)
    (hf : ∀ i ∈ a, 0 ≤ f i) (hc : ∀ i ∈ a, f i ≤ c)
    (ht : ∑ i ∈ a, f i = t) (h : c ≤ t) (half : t ≤ 2 * c) (hi : t ≤ 1) :
    negMulLog c + negMulLog (t-c) ≤ ∑ i ∈ a, negMulLog (f i) := by
  classical
  have conc := concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc (0 : ℝ) 1)
  by_cases large : ∃ i ∈ a, t-c ≤ f i
  · obtain ⟨i,hi',hlo⟩ := large
    have rest := Finset.add_sum_erase a f hi'
    rw [ht] at rest
    have low := below_cap (a.erase i) f (fun j hj => hf j (Finset.mem_of_mem_erase hj))
      (fun j hj => Finset.single_le_sum
        (fun k hk => hf k (Finset.mem_of_mem_erase hk)) hj)
    rw [← negMulLog] at low
    rw [← Finset.add_sum_erase a _ hi',add_comm (negMulLog c)]
    exact (Converse.concentrate conc (sub_nonneg.mpr h) (h.trans hi) hlo
      (hc i hi') (rest.trans (by ring))).trans (add_le_add le_rfl low)
  push Not at large
  have q := below_cap a f hf (c := t/2) (fun i h' => by linarith [large i h'])
  rw [ht] at q
  rw [add_comm]
  apply le_trans (Converse.concentrate conc (sub_nonneg.mpr h) (h.trans hi)
    (x := t/2) (y := t/2) (by linarith) (by linarith) (by ring))
  rw [negMulLog]
  linarith only [q]

variable [Fintype J] [Finite S] (μ : Law J) (f : J → S) (z : S)

theorem split_cap (lo : 1 / 2 ≤ c) (hi : μ.mass f z ≤ 1 - c)
    (cap : ∀ j, j ≠ z → μ.mass f j ≤ c) :
    negMulLog (μ.mass f z) + negMulLog c + negMulLog (1-c-μ.mass f z) ≤ μ.H f := by
  classical
  let := Fintype.ofFinite S
  have total : ∑ j, μ.mass f j = 1 := by
    simpa [μ.p.sum_eq_one] using μ.group_on f Finset.univ (by simp) (fun _ => 1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at total
  have m := μ.mass_nonneg f z
  rw [μ.H_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ z),add_assoc,
    show 1-c-μ.mass f z = 1-μ.mass f z-c by ring]
  exact add_le_add le_rfl (pack _ _ (fun i _ => μ.mass_nonneg f i)
    (fun i hi => cap i (Finset.ne_of_mem_erase hi)) (by linarith) (by linarith)
    (by linarith) (by linarith))

private theorem atom_anti (lo : 1 / 2 ≤ u) (le : u ≤ v) :
    negMulLog v ≤ negMulLog u := by
  have up : 0 < u := by linarith
  have vp := up.trans_le le
  have s := sub_le_mul_log_div vp.le up.le (fun _ => up.ne')
  rw [log_div vp.ne' up.ne'] at s
  have b : -1 ≤ log u := by
    have a := log_le_log (by norm_num) lo
    rw [one_div,log_inv] at a
    linarith only [a,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  simp only [negMulLog]
  linarith only [s,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr le)]

/-- The label j carries more than half the mass. The events of total
mass t avoid both j and z. -/
theorem split_owner (j : S) (big : 1 / 2 ≤ μ.mass f j)
    (low : 0 ≤ t) (avoid : μ.mass f z + μ.mass f j + t ≤ 1) :
    negMulLog (μ.mass f z) + binEntropy t ≤ μ.H f := by
  classical
  have m := μ.mass_nonneg f z
  have cap (k : S) (_ : k ≠ z) : μ.mass f k ≤ μ.mass f j := by
    by_cases e : k = j
    · rw [e]
    have a : μ.mass f k + μ.mass f j ≤ 1 := by
      rw [Law.mass,Law.mass,← Finset.sum_add_distrib,← μ.p.sum_eq_one]
      apply Finset.sum_le_sum
      intro i _
      by_cases a : f i = k <;> simp [a,e]
      split <;> simp [μ.p.nonneg]
    linarith
  have h := split_cap μ f z big (by linarith) cap
  have a := atom_anti big (show μ.mass f j ≤ μ.mass f j + μ.mass f z by linarith)
  have b : binEntropy t ≤ binEntropy (1-μ.mass f j-μ.mass f z) :=
    binEntropy_strictMonoOn.monotoneOn
    (show t ∈ Icc (0:ℝ) (2⁻¹) by constructor <;> linarith)
    (show 1-μ.mass f j-μ.mass f z ∈ Icc (0:ℝ) (2⁻¹) by constructor <;> linarith)
    (by linarith)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub (1-μ.mass f j-μ.mass f z),
    show 1-(1-μ.mass f j-μ.mass f z) = μ.mass f j + μ.mass f z by ring] at b
  linarith only [h,a,b]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
