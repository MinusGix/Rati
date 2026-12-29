/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportGates
import RatiSLT.RetainedTests

/-!
# Two actions and one unchanging question with all replies retained

A fixed test can measure every visible order with divergent
cumulative evidence. Its linear coefficient sees all odd orders
and its quadratic coefficient all even ones.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {Q : Question}
    {D : Type*} [MetricSpace D] {F : Population → D} {μ ν : Population} {k : ℕ}

def Cumulative (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (d : ℕ → ℝ) (k : ℕ) :=
  ¬ Summable (fun i => BinaryLink.total (L i) * (d i ^ k) ^ 2)

def Visible (Q : Question) (k : ℕ) := if Even k then quadratic Q ≠ 0 else linear Q ≠ 0

def Recorded (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (d : ℕ → ℝ) (Q : Question) (k : ℕ) :=
  Cumulative L d k ∧ Visible Q k

abbrev archive (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (d : ℕ → ℝ) (Q : Question) :=
  retainedFamily (design N d) L (fun _ => Q)

theorem archive_law (n : ℕ) :
    (archive L d Q n).law = accumulated (survey L d Q) n := rfl

theorem fixed_order_iff {m : ℕ} (hs : Vanishing (design N d)) (hm : width k ≤ m) :
    RetainedOrder ⟨fun _ => m, N, d⟩ L k ↔ Cumulative L d k := by
  have hp : 0 < m := (width_pos k).trans_le hm
  have ht : Tendsto (fun i => info m (d i)) atTop (𝓝 0) := by
    have hd : Tendsto d atTop (𝓝 0) := hs.limit
    simpa [info] using (hd.pow 2).const_mul (m : ℝ)
  unfold RetainedOrder Cumulative
  apply not_congr
  conv => rhs; rw [← summable_mul_left_iff (by positivity : (m : ℝ) ^ k ≠ 0)]
  apply summable_congr_atTop
  filter_upwards [ht.eventually_lt_const zero_lt_one] with i hi
  change (if width k ≤ m then BinaryLink.total (L i) * min 1 (info m (d i)) ^ k else 0) = _
  rw [ite_eq_left hm, min_eq_right hi.le, info, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul,
    mul_left_comm]

theorem cumulative_iff (hs : Vanishing (design N d)) :
    RetainedOrder (design N d) L k ↔ Cumulative L d k :=
  fixed_order_iff hs (width_le_two k)

theorem mixed.visible (h : mixed Q) (k : ℕ) : Visible Q k := by
  unfold Visible
  split
  · exact h.2
  exact h.1

theorem visible_contrast (hv : Visible Q k) (hn : moment k μ ≠ moment k ν) :
    ∃ c > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), c * z ^ k ≤ |yes Q z μ true - yes Q z ν true| := by
  by_cases hQ : mixed Q
  · obtain ⟨j, hj, ha, hd⟩ := first_difference (fun h => hn (congrArg (moment k) h))
    have hjk : j ≤ k := le_of_not_gt fun h => hn (ha _ h)
    obtain ⟨c, hc, ht⟩ := hQ.contrast hj ha hd
    refine ⟨c, hc, ?_⟩
    filter_upwards [ht, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with z he hz hz'
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (le_of_lt hz) (le_of_lt hz') hjk) hc.le).trans he
  obtain ⟨c, hc, ht⟩ := parity_contrast hn
  rcases Nat.even_or_odd k with he | ho
  · rw [Visible, ite_eq_left he] at hv
    have hl : linear Q = 0 := by by_contra h; exact hQ ⟨h, hv⟩
    refine ⟨|quadratic Q| * c, mul_pos (abs_pos.mpr hv) hc, ?_⟩
    filter_upwards [ht] with z hz
    rw [width_even he] at hz
    rw [probability, probability, hl, zero_mul, zero_mul, add_sub_add_left_eq_sub, ← mul_sub,
      abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  rw [Visible, ite_eq_right (Nat.not_even_iff_odd.mpr ho)] at hv
  have hq : quadratic Q = 0 := by by_contra h; exact hQ ⟨hv, h⟩
  refine ⟨|linear Q| * c, mul_pos (abs_pos.mpr hv) hc, ?_⟩
  filter_upwards [ht] with z hz
  rw [width_odd ho] at hz
  rw [probability, probability, hq, zero_mul, zero_mul, add_zero, add_zero,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

theorem recorded_gap (hs : Vanishing (design N d))
    (ha : Recorded L d Q k) (hn : moment k μ ≠ moment k ν) :
    ¬ Summable (fun i => BinaryLink.total (L i) *
      (BinaryLink.signal (design N d).individual (fun _ => Q) i μ -
        BinaryLink.signal (design N d).individual (fun _ => Q) i ν)^2) := by
  intro hh
  obtain ⟨c, hc, ht⟩ := visible_contrast ha.2 hn
  have hd : Tendsto d atTop (𝓝[>] 0) := hs.right
  apply ha.1
  refine Summable.of_norm_bounded_eventually_nat (hh.mul_left ((2 * c)^2)⁻¹) ?_
  filter_upwards [hd.eventually ht, hs.positive] with i hi hi'
  change 0 < d i at hi'
  rw [Real.norm_of_nonneg (mul_nonneg (total_nonneg _) (sq_nonneg _)),
    le_inv_mul_iff₀ (by positivity), mul_left_comm, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (total_nonneg _)
  change (2 * c * d i ^ k)^2 ≤
    (2 * yes Q (d i) μ true - 1 - (2 * yes Q (d i) ν true - 1)) ^ 2
  rw [sub_sub_sub_cancel_right, ← mul_sub, mul_assoc, mul_pow (2:ℝ), mul_pow (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((abs_of_pos (mul_pos hc (pow_pos hi' k))).trans_le hi)) (sq_nonneg _)

theorem mixed.covers (h : mixed Q) (hs : Vanishing (design N d)) :
    CoversOrders (design N d) L (fun _ => Q) :=
  fun k _ ha _ _ hn => recorded_gap hs ⟨(cumulative_iff hs).mp ha, h.visible k⟩ hn

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
