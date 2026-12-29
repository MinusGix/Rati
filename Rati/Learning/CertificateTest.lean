/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryStrength
import Rati.Learning.Payoff

/-!
# A stopping rule for measuring exact evidence with decision values

Charge a growing penalty for a false claim. For a finite
instrument the optimum eventually stops falling. Two equal values
at distinct penalties already certify the exact limiting value.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

open Rati.Math

variable {Y Θ : Type*} [Fintype Y] (K : Channel Bool Y ℝ) {k l : ℝ}

/-- Assert true for a unit reward or pay k on a false assertion.
Abstaining pays zero. The weights are unnormalized. -/
def assertion (k : ℝ) (x a : Bool) : ℝ := if a then if x then 1 else -k else 0

def bid (k : ℝ) := K.optimum (assertion k)

theorem bid_eq (k : ℝ) :
    bid K k = ∑ i, max (K true i - k * K false i) 0 := by
  rw [bid,Channel.optimum_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rati.Math.finMax_bool]
  simp [assertion,sub_eq_add_neg,mul_comm]

theorem bid_term (k : ℝ) (i : Y) :
    (if K false i = 0 then K true i else 0) ≤ max (K true i - k * K false i) 0 := by
  split
  · rename_i hi
    rw [hi,mul_zero,sub_zero]
    exact le_max_left _ _
  exact le_max_right _ _

theorem bid_lower (k : ℝ) : certified K true ≤ bid K k := by
  rw [bid_eq,certified]
  exact Finset.sum_le_sum fun i _ => bid_term K k i

theorem bid_decreasing (h : k ≤ l) : bid K l ≤ bid K k := by
  rw [bid_eq,bid_eq]
  exact Finset.sum_le_sum fun i _ => max_le_max
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h ((K false).nonneg i)) _) le_rfl

/-- The plateau starts at the greatest finite likelihood ratio. -/
theorem bid_threshold :
    bid K k = certified K true ↔ ∀ i, 0 < K false i → K true i ≤ k * K false i := by
  rw [eq_comm,certified,bid_eq]
  simp only [Bool.not_true]
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => bid_term K k i)]
  constructor
  · intro h i hi
    have hh := h i (Finset.mem_univ i)
    rw [ite_eq_right hi.ne'] at hh
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hh.symm)
  intro h i _
  rcases ((K false).nonneg i).eq_or_lt with hi|hi
  · simp [← hi,(K true).nonneg i]
  rw [ite_eq_right hi.ne',max_eq_right (sub_nonpos.mpr (h i hi))]

theorem bid_iff (h : k < l) : bid K k = bid K l ↔ bid K k = certified K true := by
  constructor
  · intro he
    rw [eq_comm,bid_eq,bid_eq] at he
    have hh := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
      (fun i _ => max_le_max (sub_le_sub_left
        (mul_le_mul_of_nonneg_right h.le ((K false).nonneg i)) (K true i))
        (le_refl (0:ℝ)))).mp he
    apply (bid_threshold K).mpr
    intro i hi
    have lt := mul_lt_mul_of_pos_right h hi
    by_contra! ht
    exact (max_lt (sub_lt_sub_left lt (K true i)) (sub_pos.mpr ht)).not_ge
      ((le_max_left _ _).trans_eq (hh i (Finset.mem_univ i)).symm)
  intro he
  exact le_antisymm (he.trans_le (bid_lower K l)) (bid_decreasing K h.le)

/-- No prior knowledge of the smallest nonzero probability is needed. -/
theorem bid_stops : ∀ᶠ n : ℕ in atTop, bid K n = bid K (n+1) := by
  have ht : ∀ᶠ n : ℕ in atTop, ∀ i, K true i / K false i ≤ n :=
    eventually_all.mpr fun i =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ht] with n hn
  exact (bid_iff K (lt_add_one _)).mpr
    ((bid_threshold K).mpr fun i hi => (div_le_iff₀ hi).mp (hn i))

/-- A known lower bound on nonzero masses suffices to set one price. -/
theorem bid_floor {d : ℝ} (hd : 0 < d) (hf : ∀ i, 0 < K false i → d ≤ K false i) :
    bid K (1 / d) = certified K true := by
  apply (bid_threshold K).mpr
  intro i hi
  exact ((K true).le_one i).trans ((one_div_mul_cancel hd.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (hf i hi) (one_div_pos.mpr hd).le))

theorem bid_unit : 0 < bid K 1 ↔ K false ≠ K true := by
  rw [bid_eq]
  constructor
  · intro h he
    simp [he] at h
  intro h
  by_contra! hu
  have hs : ∑ i, (K true i - K false i) = 0 := by rw [Finset.sum_sub_distrib,sum_eq_one,
    sum_eq_one,sub_self]
  simp only [one_mul] at hu
  have hl (i) : K true i ≤ K false i := sub_nonpos.mp (le_trans (le_max_left _ (0:ℝ))
    ((Finset.single_le_sum (f:=fun j => max (K true j-K false j) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)).trans hu))
  apply h
  ext i
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun j _ => sub_nonpos.mpr (hl j))] at hs
  exact (sub_eq_zero.mp (hs i (Finset.mem_univ _))).symm

/-- Read the whole sample-size classification from survey strength
and the assertion payoffs at one and any observed plateau. -/
theorem recovery_at_stop {U : Channel Θ Bool ℝ} (h : BiasRange U 0 (1 / 2))
    {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hl : k < l) (he : bid K k = bid K l) :
    Vanishing (K.comp U) U M N ↔
      0 < bid K 1 ∧
        if 0 < min (bid K k) (BinaryLink.strength K)
        then AtLeast M N (1 / min (bid K k) (BinaryLink.strength K))
        else Superquadratic M N := by
  rw [bid_unit,(bid_iff K hl).mp he]
  exact survey_recovery K h hn

end Rati.Learning.SampleConversion.BinarySource
