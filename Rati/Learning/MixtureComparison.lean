/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MixturePolynomial
import Rati.Learning.TwoStateLimit
import Rati.Learning.TwoPointLoss

/-!
# Exact comparison of repeated binary mixtures

After extending the probability identity to signed weights, the
absolute sum can only decrease under a simulation. The absolute
sum of a product is the product of the absolute sums. Cancelling
the common power gives every binary testing inequality.
-/

noncomputable section
namespace Rati.Learning.Channel.BinaryMixture
open Set TwoState

variable {Θ Y Z : Type*} [Fintype Y] [Fintype Z] {m n : ℕ}

theorem absolute_sum (G : Channel Y Z ℝ) (a : Y → ℝ) :
    ∑ z, |∑ y, a y * G y z| ≤ ∑ y, |a y| := by
  refine le_trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  simp_rw [abs_mul, abs_of_nonneg ((G y).nonneg _)]
  rw [← Finset.mul_sum, (G y).sum_eq_one, mul_one]

theorem absolute_product (a : Y → ℝ) (n : ℕ) :
    ∑ y : Fin n → Y, |∏ i, a (y i)| = (∑ y, |a y|) ^ n := by
  simpa [Finset.abs_prod] using
    (Fintype.prod_sum (fun (_ : Fin n) (y : Y) => |a y|)).symm

variable {K : Channel Bool Y ℝ} {L : Channel Bool Z ℝ} {T : Channel Θ Bool ℝ}

/-- A family of necessary tests even when the sample sizes differ. -/
theorem absolute_bound (ht : Enough T (max m n))
    (h : ((K.comp T).iid m).BlackwellDominates ((L.comp T).iid n)) (t : ℝ) :
    (∑ z, |row L t z|) ^ n ≤ (∑ y, |row K t y|) ^ m := by
  obtain ⟨G, he⟩ := h
  rw [← absolute_product, ← absolute_product]
  simp_rw [← signed_rows ht G he t]
  exact absolute_sum G _

theorem risk_norm (K : Channel Bool Y ℝ) (x : ℝ) :
    ∑ y, |x * K false y - (1-x) * K true y| = 1 - 2 * risk K 1 x := by
  have hm (a b : ℝ) : |a-b| = a+b - 2 * min a b := by
    rcases le_total a b with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring
  simp_rw [hm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, (K false).sum_eq_one, (K true).sum_eq_one]
  simp only [risk, mul_comm x (K false _), mul_comm (1-x) (K true _)]
  ring

theorem risk_at (K : Channel Bool Y ℝ) {x : ℝ} (h : x ≠ 1 / 2) :
    |2*x-1| * ∑ y, |row K ((x-1)/(2*x-1)) y| = 1 - 2 * risk K 1 x := by
  rw [← risk_norm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← abs_mul]
  congr 1
  have : 2*x-1 ≠ 0 := fun e => h (by linarith)
  unfold row
  field_simp
  ring

theorem risk_le (ht : Enough T n) (hn : 0 < n)
    (h : ((K.comp T).iid n).BlackwellDominates ((L.comp T).iid n)) (x : ℝ) :
    risk K 1 x ≤ risk L 1 x := by
  have hc : IsClosed {x | risk K 1 x ≤ risk L 1 x} :=
    isClosed_le (by unfold risk; fun_prop) (by unfold risk; fun_prop)
  refine closure_minimal ?_ hc ((dense_compl_singleton (1 / 2 : ℝ)) x)
  intro t ht'
  have hh := absolute_bound (by rwa [max_self]) h ((t-1)/(2*t-1))
  have hp := mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ hn.ne'
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hh) (abs_nonneg (2*t-1))
  rw [risk_at L ht', risk_at K ht'] at hp
  change risk K 1 t ≤ risk L 1 t
  linarith

/-- A single joint simulator for the repeated population experiments
exists exactly when there is a simulator for the two pure rows.
The population grid need not include either pure row. -/
theorem dominates_iff (ht : Enough T n) (hn : 0 < n) :
    ((K.comp T).iid n).BlackwellDominates ((L.comp T).iid n) ↔ K.BlackwellDominates L := by
  have : Nonempty Z := by
    by_contra! hz
    have he := (L true).sum_eq_one
    simp at he
  exact ⟨fun h => dominates_iff_risk.mpr fun x _ => risk_le ht hn h x,
    fun h => (h.precomp T).iid n⟩

/-- Keep the observation with probability r. Every erasure is marked. -/
def retain (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : Channel Bool (Option Bool) ℝ :=
  disclosure (fun _ => 1-r) fun _ => ⟨sub_nonneg.mpr hr.2, sub_le_self 1 hr.1⟩

theorem retain_iff (L : Channel Bool Z ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (retain r hr).BlackwellDominates L ↔ tvDist (L false) (L true) ≤ r := by
  have hp := sub_nonneg.mpr hr.2
  rw [retain, binary_disclosure_iff]
  simp_rw [← mul_min_of_nonneg _ _ hp]
  rw [← Finset.mul_sum, sum_min_eq_one_sub_tvDist]
  rcases hp.eq_or_lt with h|h
  · have : r = 1 := by linarith
    rw [this]
    simp [tvDist_le_one]
  rw [mul_le_mul_iff_right₀ h]
  exact sub_le_sub_iff_left _

/-- Repetition cannot lower the exact retention threshold. -/
theorem retain_iid_iff (ht : Enough T n) (hn : 0 < n) (L : Channel Bool Z ℝ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (((retain r hr).comp T).iid n).BlackwellDominates ((L.comp T).iid n) ↔
      tvDist (L false) (L true) ≤ r := by
  rw [dominates_iff ht hn, retain_iff]

theorem row_total (K : Channel Bool Y ℝ) (t : ℝ) : ∑ y, row K t y = 1 := by
  unfold row
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (K false).sum_eq_one, (K true).sum_eq_one]
  ring

/-- A probability vector even at an extrapolated parameter must be
sent to another probability vector there. Extra input samples do
not help with this obstruction. -/
theorem row_nonneg (ht : Enough T (max m n)) (hn : 0 < n)
    (h : ((K.comp T).iid m).BlackwellDominates ((L.comp T).iid n))
    {t : ℝ} (hk : ∀ y, 0 ≤ row K t y) (z : Z) : 0 ≤ row L t z := by
  have hu := absolute_bound ht h t
  simp_rw [abs_of_nonneg (hk _)] at hu
  rw [row_total, one_pow] at hu
  have hle : (∑ j, |row L t j|) ≤ 1 := by
    exact le_of_pow_le_pow_left₀ hn.ne' zero_le_one (by rwa [one_pow])
  by_contra! hz
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => le_abs_self (row L t j))
    ⟨z, Finset.mem_univ z, by rw [abs_of_neg hz]; linarith⟩
  rw [row_total] at hh
  exact (not_lt.mpr hle) hh

theorem tv_rows (K : Channel Bool Y ℝ) (T : Channel Θ Bool ℝ) (x y : Θ) :
    tvDist (K.comp T x) (K.comp T y) =
      |T x true - T y true| * tvDist (K false) (K true) := by
  have he (j : Y) : K.comp T x j - K.comp T y j =
      (T x true - T y true) * (K true j - K false j) := by
    rw [← row_at, ← row_at, row, row]
    ring
  simp only [tvDist, he, abs_mul, abs_sub_comm (K true _) (K false _), ← Finset.mul_sum]
  ring

/-- Keep a record with weight a. The residual law can be generated
without seeing either the bit or the record. -/
theorem dilute {A B : Channel Bool Y ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ y, a * A false y ≤ B false y)
    (he : ∀ y, a * (A false y - A true y) = B false y - B true y) :
    A.BlackwellDominates B := by
  classical
  let G : Channel Y Y ℝ := ⟨fun i => {
    prob y := (B false y - a * A false y) + (if y = i then a else 0)
    nonneg y := add_nonneg (sub_nonneg.mpr (hl y)) (by split <;> first | exact ha | exact le_rfl)
    sum_eq_one := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [(A false).sum_eq_one, (B false).sum_eq_one] }⟩
  refine ⟨G, ?_⟩
  ext i y
  simp only [comp_apply, G, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    (A i).sum_eq_one, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  cases i
  · ring
  linarith only [he y]

end Rati.Learning.Channel.BinaryMixture
