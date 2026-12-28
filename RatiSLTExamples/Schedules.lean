/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.Vanishing
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Fresh batches and cumulative experiments

With decay i^(-α), retaining old observations changes the answer at
α = 1 / 2. The cumulative design still learns, even with an unknown
amplitude. In a fresh batch each observation uses the final mismatch.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open SingularLearningTheory MeasureTheory Filter Finset

/-- In a new experiment of size n all n observations use d n. -/
def batch (d : ℕ → ℝ) : Design := fun n _ => d n

/-- Keep the first n observations. The first uses d 1. -/
def cumulative (d : ℕ → ℝ) : Design := fun _ i => d (i.val + 1)

theorem strength_batch (d : ℕ → ℝ) (n : ℕ) :
    strength (batch d n) = n * (d n) ^ 2 := by
  simp [strength, batch]

theorem strength_cumulative (d : ℕ → ℝ) (n : ℕ) :
    strength (cumulative d n) = ∑ i ∈ range n, d (i + 1) ^ 2 :=
  Fin.sum_univ_eq_sum_range (fun i => d (i + 1) ^ 2) n

theorem cumulative_diverges_iff (d : ℕ → ℝ) :
    Tendsto (fun n => strength (cumulative d n)) atTop atTop ↔
      ¬ Summable (fun i => d i ^ 2) := by
  simp_rw [strength_cumulative]
  rw [← summable_nat_add_iff 1]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => sq_nonneg _)).symm

/-- Polynomial attenuation. The value at index zero is never observed. -/
def decay (α : ℝ) (n : ℕ) := (n : ℝ) ^ (-α)

variable {α : ℝ} {n : ℕ}

theorem abs_decay_le_one (ha : 0 ≤ α) (hn : 1 ≤ n) : |decay α n| ≤ 1 := by
  unfold decay
  rw [abs_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr ha)

theorem batch_bounded (ha : 0 ≤ α) : ∀ n i, |batch (decay α) n i| ≤ 1 :=
  fun _ i => abs_decay_le_one ha (Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))

theorem cumulative_bounded (ha : 0 ≤ α) : ∀ n i, |cumulative (decay α) n i| ≤ 1 :=
  fun _ i => abs_decay_le_one ha (Nat.succ_pos i.val)

theorem decay_sq (α : ℝ) (n : ℕ) : decay α n ^ 2 = (n : ℝ) ^ (-(2 * α)) := by
  rw [decay, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  norm_num
  ring

theorem strength_batch_decay (α : ℝ) (hn : 1 ≤ n) :
    strength (batch (decay α) n) = (n : ℝ) ^ (1 - 2 * α) := by
  rw [strength_batch, decay_sq, sub_eq_add_neg,
    Real.rpow_add (by exact_mod_cast (show 0 < n from hn)), Real.rpow_one]

theorem batch_diverges_iff (α : ℝ) :
    Tendsto (fun n => strength (batch (decay α) n)) atTop atTop ↔ α < 1 / 2 := by
  constructor
  · intro ht
    by_contra! ha
    obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (ht.eventually (eventually_gt_atTop 1))).exists
    rw [strength_batch_decay _ hn] at hlarge
    exact hlarge.not_ge (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (by linarith))
  · intro ha
    refine ((tendsto_rpow_atTop (show 0 < 1 - 2 * α by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using (strength_batch_decay _ hn).symm

theorem cumulative_decay_diverges_iff (α : ℝ) :
    Tendsto (fun n => strength (cumulative (decay α) n)) atTop atTop ↔ α ≤ 1 / 2 := by
  rw [cumulative_diverges_iff]
  simp_rw [decay_sq, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [Real.summable_nat_rpow_inv, not_lt]
  constructor <;> intro h <;> linarith

theorem strength_critical_batch (hn : 1 ≤ n) :
    strength (batch (decay (1 / 2)) n) = 1 := by
  rw [strength_batch_decay _ hn]
  norm_num

theorem strength_critical_cumulative (n : ℕ) :
    strength (cumulative (decay (1 / 2)) n) = harmonic n := by
  rw [strength_cumulative, harmonic, Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [decay_sq]
  norm_num [Real.rpow_neg_one]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool}

theorem batch_consistency (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (ha : 0 ≤ α) :
    (TendstoInMeasure P (knownCost (batch (decay α)) Xs) atTop (fun _ => 0) ↔ α < 1 / 2) ∧
    (TendstoInMeasure P (latentCost (batch (decay α)) Xs) atTop (fun _ => 0) ↔ α < 1 / 2) := by
  rw [knownCost_consistent_iff hiid (batch_bounded ha),
    latentCost_consistent_iff hiid (batch_bounded ha), batch_diverges_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem cumulative_consistency (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (ha : 0 ≤ α) :
    (TendstoInMeasure P (knownCost (cumulative (decay α)) Xs) atTop (fun _ => 0) ↔ α ≤ 1 / 2) ∧
    (TendstoInMeasure P (latentCost (cumulative (decay α)) Xs) atTop (fun _ => 0) ↔ α ≤ 1 / 2) := by
  rw [knownCost_consistent_iff hiid (cumulative_bounded ha),
    latentCost_consistent_iff hiid (cumulative_bounded ha), cumulative_decay_diverges_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Earlier observations are at least as informative as the final one. -/
theorem batch_le_cumulative (ha : 0 ≤ α) (n : ℕ) :
    strength (batch (decay α) n) ≤ strength (cumulative (decay α) n) := by
  apply sum_le_sum
  intro i _
  unfold batch cumulative
  rw [decay_sq, decay_sq]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast i.isLt)
    (by linarith)

/-- Integral comparison for the accumulated strength below the threshold. -/
theorem cumulative_le_power (ha : 0 ≤ α) (ha' : α < 1 / 2) (hn : 1 ≤ n) :
    strength (cumulative (decay α) n) ≤ (n : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [strength_cumulative, sum_range_succ']
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(2 * α))) (Set.Icc 1 (1 + m)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy
      (by linarith)
  have hb := hanti.sum_le_integral
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    show -(2 * α) + 1 = 1 - 2 * α by ring, add_comm (1:ℝ)] at hb
  simp_rw [decay_sq, Nat.cast_succ, Nat.cast_zero, zero_add, Real.one_rpow]
  simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] at hb
  have hpos : 0 < 1 - 2 * α := by linarith
  rw [le_div_iff₀ hpos] at hb ⊢
  nlinarith

private theorem rates_of_strength (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    {D : Design} (hd : ∀ n i, |D n i| ≤ 1) {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) {C : ℝ} (hC : 0 < C)
    (hcmp : ∀ᶠ n in atTop, s n ≤ 2 + strength (D n) ∧ 2 + strength (D n) ≤ C * s n) :
    HasRateInProbability P (knownCost D Xs) (fun n => (s n)⁻¹) ∧
    HasRateInProbability P (latentCost D Xs) (fun n => (Real.log (s n))⁻¹) := by
  constructor
  · refine (knownCost_rate hiid hd).of_comparable (inv_pos.mpr hC) zero_lt_one ?_
    filter_upwards [hcmp, hs.eventually (eventually_gt_atTop 0)] with n hn hp
    rw [one_mul, ← mul_inv]
    exact ⟨inv_anti₀ (hp.trans_le hn.1) hn.2, inv_anti₀ hp hn.1⟩
  · refine (latentCost_rate hiid hd).of_comparable
      (inv_pos.mpr (by norm_num : (0 : ℝ) < 2)) zero_lt_one ?_
    filter_upwards [hcmp, hs.eventually (eventually_gt_atTop 1),
      hs.eventually (eventually_ge_atTop C)] with n hn hp hc
    have hpos := zero_lt_one.trans hp
    have hup : Real.log (2 + strength (D n)) ≤ 2 * Real.log (s n) := by
      rw [two_mul, ← Real.log_mul hpos.ne' hpos.ne']
      exact Real.log_le_log (hpos.trans_le hn.1)
        (hn.2.trans (mul_le_mul_of_nonneg_right hc hpos.le))
    rw [one_mul, ← mul_inv]
    exact ⟨inv_anti₀ (Real.log_pos (hp.trans_le hn.1)) hup,
      inv_anti₀ (Real.log_pos hp) (Real.log_le_log hpos hn.1)⟩

/-- At the critical decay, the unknown amplitude costs a second logarithm. -/
theorem critical_cumulative_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) :
    HasRateInProbability P (knownCost (cumulative (decay (1 / 2))) Xs)
      (fun n => (Real.log n)⁻¹) ∧
    HasRateInProbability P (latentCost (cumulative (decay (1 / 2))) Xs)
      (fun n => (Real.log (Real.log n))⁻¹) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine rates_of_strength hiid (cumulative_bounded (by norm_num)) ht
    (by norm_num : (0 : ℝ) < 4) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1 : ℕ)]
    with n h hn
  rw [strength_critical_cumulative]
  have hl : Real.log n ≤ harmonic n := (Real.log_le_log (by exact_mod_cast hn : 0 < (n : ℝ))
    (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ↑(n+1))).trans (log_add_one_le_harmonic n)
  constructor <;> linarith [harmonic_le_one_add_log n]

/-- Any experiment with strength between the fresh and cumulative
designs has these two rates in the subcritical regime. -/
theorem subcritical_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (ha : 0 ≤ α) (ha' : α < 1 / 2) {D : Design} (hd : ∀ n i, |D n i| ≤ 1)
    (hlo : ∀ n, strength (batch (decay α) n) ≤ strength (D n))
    (hhi : ∀ n, strength (D n) ≤ strength (cumulative (decay α) n)) :
    HasRateInProbability P (knownCost D Xs) (fun n => ((n : ℝ) ^ (1 - 2 * α))⁻¹) ∧
    HasRateInProbability P (latentCost D Xs) (fun n => (Real.log n)⁻¹) := by
  have hp : 0 < 1 - 2 * α := by linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 2 * α)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  obtain ⟨h, h'⟩ := rates_of_strength hiid hd ht
    (show 0 < 2 + (1 - 2 * α)⁻¹ by positivity) (by
      filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1)] with n hn ht'
      constructor
      · rw [← strength_batch_decay _ hn]
        exact (hlo n).trans (le_add_of_nonneg_left (by norm_num))
      · have hup := (hhi n).trans (cumulative_le_power ha ha' hn)
        rw [div_eq_inv_mul] at hup
        rw [add_mul]
        exact add_le_add (by simpa using mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2))
          hup)
  refine ⟨h, h'.of_comparable (inv_pos.mpr hp) (inv_pos.mpr hp) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.log_rpow (by positivity), mul_inv]
  exact ⟨le_rfl, le_rfl⟩

theorem subcritical_batch_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (ha : 0 ≤ α) (ha' : α < 1 / 2) :
    HasRateInProbability P (knownCost (batch (decay α)) Xs)
      (fun n => ((n : ℝ) ^ (1 - 2 * α))⁻¹) ∧
    HasRateInProbability P (latentCost (batch (decay α)) Xs) (fun n => (Real.log n)⁻¹) :=
  subcritical_rates hiid ha ha' (batch_bounded ha) (fun _ => le_rfl) (batch_le_cumulative ha)

theorem subcritical_cumulative_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (ha : 0 ≤ α) (ha' : α < 1 / 2) :
    HasRateInProbability P (knownCost (cumulative (decay α)) Xs)
      (fun n => ((n : ℝ) ^ (1 - 2 * α))⁻¹) ∧
    HasRateInProbability P (latentCost (cumulative (decay α)) Xs) (fun n => (Real.log n)⁻¹) :=
  subcritical_rates hiid ha ha' (cumulative_bounded ha) (batch_le_cumulative ha) (fun _ => le_rfl)

end Rati.SLT.DiscountProbe
