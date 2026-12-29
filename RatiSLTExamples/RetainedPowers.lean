/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RetainedBits
import RatiSLTExamples.PanelPooling

/-!
# The extra order of evidence from a growing archive

At mismatch n to the minus α with n actions per person, retaining
the replies changes the required population growth exponent by
one and includes equality. A phase boundary with one unit of
effective evidence per panel becomes learnable.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {α β l : ℝ} {k : ℕ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links (powers α β) Y}

theorem capped_power (α : ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    min 1 (info n (decay α n)) ^ k = (n : ℝ) ^ (-observationCost α k) := by
  have hu : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : info n (decay α n) = (n : ℝ) ^ (1 - 2 * α) :=
    (info_strength _ _).trans (strength_batch_decay α hn)
  rw [he, observationCost]
  rcases le_total (2 * α - 1) 0 with h | h
  · rw [max_eq_left h, mul_zero, neg_zero, Real.rpow_zero, min_eq_left
      (Real.one_le_rpow hu (by linarith)), one_pow]
  rw [max_eq_right h, min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 1
  ring

theorem PowerLoss.weight_bounds (h : PowerLoss L l) (hb : 0 ≤ β) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let A := (n : ℝ) ^ (β - l - observationCost α k)
      A ≤ linkWeight (powers α β) L k n ∧ linkWeight (powers α β) L k n ≤ 2 * A := by
  filter_upwards [h, eventually_ge_atTop (width k)] with n he hn
  have hn' : 1 ≤ n := (width_pos _).trans_le hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn')
  have hl := Real.one_le_rpow (by exact_mod_cast hn' : (1 : ℝ) ≤ n) hb
  have hN : ((powers α β).N n : ℝ) ≤ 2 * (n : ℝ) ^ β :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ β)).le.trans (by linarith)
  have ha : (n : ℝ) ^ (β - l - observationCost α k) =
      (n : ℝ) ^ β * decay l n * (n : ℝ) ^ (-observationCost α k) := by
    rw [decay, ← Real.rpow_add hp, ← Real.rpow_add hp, sub_eq_add_neg, sub_eq_add_neg]
  dsimp only
  rw [linkWeight, ite_eq_left (show width k ≤ (powers α β).m n from hn), he, ha]
  change _ ≤ _ * min 1 (info n (decay α n)) ^ k ∧
    _ * min 1 (info n (decay α n)) ^ k ≤ _
  rw [capped_power _ _ hn', ← mul_assoc 2, ← mul_assoc 2]
  have hd : 0 ≤ decay l n := by unfold decay; positivity
  exact ⟨mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hd) (by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hd) (by positivity)⟩

theorem PowerLoss.retained_order (h : PowerLoss L l) (hb : 0 ≤ β) (k : ℕ) :
    RetainedOrder (powers α β) L k ↔ l + observationCost α k ≤ β + 1 := by
  have hh : Summable (linkWeight (powers α β) L k) ↔
      Summable (fun n : ℕ => (n : ℝ) ^ (β - l - observationCost α k)) := by
    constructor
    · intro ht
      refine Summable.of_norm_bounded_eventually_nat ht ?_
      filter_upwards [h.weight_bounds hb k] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      exact hn.1
    intro ht
    refine Summable.of_norm_bounded_eventually_nat (ht.mul_left 2) ?_
    filter_upwards [h.weight_bounds hb k] with n hn
    rw [Real.norm_of_nonneg (linkWeight_nonneg _ _ _ _)]
    exact hn.2
  rw [RetainedOrder, hh, Real.summable_nat_rpow, not_lt]
  constructor <;> intro ha <;> linarith

theorem PowerLoss.retained_moment (h : PowerLoss L l) (ha : 0 < α) (hb : 0 ≤ β) (hk : 0 < k) :
    WithHistory L (powers α β).individual (moment k) ↔ l + observationCost α k ≤ β + 1 :=
  (withHistory_moment_iff (powers_vanish ha β) hk).trans (h.retained_order hb k)

theorem PowerLoss.three_thresholds (h : PowerLoss L l) (ha : 0 < α) (hb : 0 < β) (hk : 0 < k) :
    (Adaptive L (powers α β).individual (moment k) ↔ l + observationCost α k < β) ∧
    (Joint L (powers α β).experiments (moment k) ↔ max l (observationCost α k) < β) ∧
    (WithHistory L (powers α β).individual (moment k) ↔ l + observationCost α k ≤ β + 1) :=
  ⟨h.local_moment ha hb hk, h.joint_moment ha hb hk, h.retained_moment ha hb.le hk⟩

namespace Pooling

theorem unmarked_order (k : ℕ) : RetainedOrder design unmarked k ↔ k ≤ 2 := by
  have he : linkWeight design unmarked k =ᶠ[atTop]
      fun n => (n : ℝ) ^ (1 - (k : ℝ)) := by
    filter_upwards [eventually_ge_atTop (width k)] with n hn
    have hn' : 1 ≤ n := (width_pos _).trans_le hn
    have hu : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    rw [linkWeight, ite_eq_left (show width k ≤ design.m n from hn), flip_strength_sum,
      evidence hn', min_eq_right (inv_le_one_of_one_le₀ hu), inv_pow,
      Real.rpow_sub (zero_lt_one.trans_le hu), Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv]
  rw [RetainedOrder, summable_congr_atTop he, Real.summable_nat_rpow, not_lt]
  have hh : -1 ≤ 1 - (k : ℝ) ↔ (k : ℝ) ≤ 2 := by constructor <;> intro h <;> linarith
  rw [hh]
  norm_cast

theorem unmarked_kept {D : Type*} [MetricSpace D] {F : Population → D} (hf : Continuous F) :
    WithHistory unmarked design.individual F ↔ FromMoments (fun j => j ≤ 2) F := by
  rw [withHistory_iff attenuates hf]
  have he : RetainedOrder design unmarked = fun k => k ≤ 2 :=
    funext fun k => propext (unmarked_order k)
  rw [he]

theorem unmarked_three {D : Type*} [MetricSpace D] {F : Population → D} (hf : Continuous F) :
    (Adaptive unmarked design.individual F ↔ ∀ μ ν, F μ = F ν) ∧
    (WithHistory unmarked design.individual F ↔ FromMoments (fun j => j ≤ 2) F) ∧
    Joint unmarked design.experiments F :=
  ⟨only_constants hf, unmarked_kept hf, all_pooled hf⟩

end Pooling

namespace RareReplies

/-- One new person with n actions. Each bit is either kept with
probability 1/n, or flipped with probability (1 - 1/n)/2. -/
abbrev design := powers (1 / 4) 0

theorem one_person (n : ℕ) : design.N n = 1 := by simp [design, powers]

theorem reliability (n : ℕ) : decay 1 n ∈ Icc (0 : ℝ) 1 := by
  cases n with
  | zero => norm_num [decay]
  | succ n =>
    exact ⟨by unfold decay; positivity,
      (le_abs_self _).trans (abs_decay_le_one zero_le_one (Nat.succ_pos _))⟩

abbrev marked := erasures reliability design
abbrev unmarked := flips reliability design

theorem accuracy (n : ℕ) (j : Fin (design.N n)) :
    (unmarked n j).optimum (Channel.guess (fun _ => 1 / 2)) = (1 + (n : ℝ)⁻¹) / 2 ∧
    (marked n j).optimum (Channel.guess (fun _ => 1 / 2)) = (1 + (n : ℝ)⁻¹) / 2 := by
  simpa only [decay, Real.rpow_neg_one] using report_accuracy reliability (S := design) n j

theorem marked_power : PowerLoss marked 1 :=
  erasure_cost reliability (Eventually.of_forall fun _ => rfl)

theorem unmarked_power : PowerLoss unmarked 2 := by
  simpa using flip_cost (α := 1 / 4) (β := 0) (γ := 1) reliability
    (Eventually.of_forall fun _ => rfl)

theorem available (k : ℕ) : RetainedOrder design marked k := by
  apply (marked_power.retained_order le_rfl k).mpr
  norm_num [observationCost]

theorem unavailable (k : ℕ) : ¬ RetainedOrder design unmarked k := by
  rw [unmarked_power.retained_order le_rfl]
  norm_num [observationCost]

theorem marked_law :
    ∃ b : ∀ i, Row (design.m i) → Bool, Estimable
      (retained marked design.individual (fun i => Channel.ofDet (b i)))
      (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph (Ω := Signal)) := by
  have hs : Vanishing design := powers_vanish (by norm_num) 0
  obtain ⟨b, hb⟩ := deterministic_cover hs marked
  exact ⟨b, (hb.estimable_iff hs
    MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph.continuous).mpr
      ((from_retained_law_iff design marked).mpr (fun k _ => available k))⟩

theorem unmarked_constants {D : Type*} [MetricSpace D] {F : Population → D} (hf : Continuous F) :
    WithHistory unmarked design.individual F ↔ ∀ μ ν, F μ = F ν := by
  have hs : Vanishing design := powers_vanish (by norm_num) 0
  rw [withHistory_iff hs hf]
  exact ⟨fun h μ ν => h μ ν fun j _ hj => (unavailable j hj).elim, fun h μ ν _ => h μ ν⟩

/-- Without capping the contribution of a single record, even the
second moment would appear to be affordable through unmarked flips. -/
theorem uncapped_diverges :
    ¬ Summable (fun n => BinaryLink.total (unmarked n) * info (design.m n) (design.d n) ^ 2) := by
  have hh : (fun n => BinaryLink.total (unmarked n) * info (design.m n) (design.d n) ^ 2)
      =ᶠ[atTop] fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    rw [flips_total, one_person, Nat.cast_one, one_mul, decay_sq]
    change _ * info n (decay (1 / 4) n) ^ 2 = _
    have he : info n (decay (1 / 4) n) = (n : ℝ) ^ (1 - 2 * (1 / 4 : ℝ)) :=
      (info_strength _ _).trans (strength_batch_decay (1 / 4) hn)
    rw [he, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp]
    norm_num
  rw [summable_congr_atTop hh, Real.summable_nat_rpow]
  exact lt_irrefl _

end RareReplies

end Rati.SLT.DiscountProbe.FreshPanel
