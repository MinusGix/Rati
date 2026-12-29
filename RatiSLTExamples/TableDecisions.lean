/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportActions
import RatiSLTExamples.RetainedGate
import RatiSLTExamples.ActionWitness
import RatiSLTExamples.AsymmetricPrediction

/-!
# Choosing a question before learning which action is needed

One new person and one noiseless bit at each date. Equal-cost sign
prediction needs the odd coefficient. The exclusion menu needs the
even one. A fixed unequal prediction cost requires both, however
small the change. At the threshold four deterministic tables are
ready for either use.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open TwoReports

variable {Q : Question} {c α : ℝ} {b : ℕ}
abbrev tableStream (α : ℝ) (Q : Question) := stream (fun i => decay α (i+1)) Q

theorem table_orders (Q : Question) (ha : 0 < α) {k : ℕ} (hk : 0 < k) :
    Recorded wire (fun i => decay α (i+1)) Q k ↔ α * k ≤ 1 / 2 ∧ Visible Q k := by
  have hs : Vanishing (design (fun _ => 1) (fun i => decay α (i+1))) :=
    successivePowers_vanish 2 ha
  exact (archive_moment_iff hs hk).symm.trans (table_power_iff Q ha hk)

namespace SignPrediction

def Predict (α c : ℝ) (Q : Question) :=
  ∃ R, ActsUniformly (tableStream α Q) (actionRegret (utility c)) R

theorem table_threshold (ha : 0 < α) (hc : 0 < c) :
    Predict α c Q ↔ (α ≤ 1 / 2 ∧ linear Q ≠ 0) ∧
      (c = 1 ∨ α ≤ 1 / 4 ∧ quadratic Q ≠ 0) := by
  have hs : Vanishing (design (fun _ => 1) (fun i => decay α (i+1))) :=
    successivePowers_vanish 2 ha
  rw [Predict, tableStream, stream, utility, table_polynomial_regret hs]
  have hi : Recorded wire (fun i => decay α (i+1)) Q 1 ↔ α ≤ 1 / 2 ∧ linear Q ≠ 0 := by
    rw [table_orders Q ha one_pos, Visible, ite_eq_right (by decide : ¬ Even 1)]
    norm_num
  have hj : Recorded wire (fun i => decay α (i+1)) Q 2 ↔ α ≤ 1 / 4 ∧ quadratic Q ≠ 0 := by
    rw [table_orders Q ha (by decide : 0 < 2), Visible, ite_eq_left (by decide : Even 2)]
    refine and_congr ?_ Iff.rfl
    norm_num
    constructor <;> intro <;> linarith
  simp_rw [relevant hc]
  rw [← hi, ← hj]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), or_iff_not_imp_left.mpr fun hn => h _ (Or.inr ⟨rfl, hn⟩)⟩
  rintro ⟨h₁, h₂⟩ k (rfl | ⟨rfl, hn⟩)
  · exact h₁
  exact h₂.resolve_left hn

theorem equal_table (ha : 0 < α) :
    Predict α 1 Q ↔ α ≤ 1 / 2 ∧ linear Q ≠ 0 := by
  simp [table_threshold ha one_pos]

theorem unequal_table (ha : 0 < α) (hc : 0 < c) (hn : c ≠ 1) :
    Predict α c Q ↔ α ≤ 1 / 4 ∧ mixed Q := by
  rw [table_threshold ha hc, or_iff_right hn, mixed]
  exact ⟨fun h => ⟨h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨by linarith [h.1], h.2.1⟩, h.1, h.2.2⟩⟩

end SignPrediction

namespace Exclusion

theorem order_iff {J : ℕ → Prop}
    (lower : ∀ {i j}, J i → j ≤ i → width j = width i → J j) (hb : 2 ≤ b) :
    CommonActionOn (orderFeatures J) (loss (b := b)) univ ↔ J 2 := by
  have : NeZero b := ⟨by omega⟩
  constructor
  · intro h
    by_contra hn
    obtain ⟨a, ha⟩ := h (world (0 : Fin b)) (mem_univ _)
    have he (j : {k : ℕ // 0 < k ∧ J k}) :
        orderFeatures J j (world (0 : Fin b)) = orderFeatures J j (world a) := by
      rcases Nat.even_or_odd j.val with hj | hj
      · have hx := j.property.1
        have h₂ : 2 ≤ j.val := by obtain ⟨l, hl⟩ := hj; omega
        exact False.elim (hn (lower j.property.2 h₂
          (by rw [width_even (by decide : Even 2), width_even hj])))
      exact (world_odd _ hj).trans (world_odd _ hj).symm
    exact one_ne_zero ((by simp [loss_world] : (1 : ℝ) = loss (world a) a).trans
      (ha _ (mem_univ _) he))
  intro h μ _
  obtain ⟨a, ha⟩ := small_list (show 1 < b by omega) (fun _ => μ)
  refine ⟨a, fun ν _ he => ?_⟩
  have e : moment 2 μ = moment 2 ν := he ⟨2, by decide, h⟩
  simpa only [loss, e] using ha 0

def Exclude (α : ℝ) (Q : Question) (b : ℕ) :=
  ∃ R, ActsUniformly (tableStream α Q) (loss (b := b)) R

theorem table_threshold (ha : 0 < α) (hb : 2 ≤ b) :
    Exclude α Q b ↔ α ≤ 1 / 4 ∧ quadratic Q ≠ 0 := by
  have : NeZero b := ⟨by omega⟩
  have hs : Vanishing (design (fun _ => 1) (fun i => decay α (i+1))) :=
    successivePowers_vanish 2 ha
  rw [Exclude, tableStream, stream, table_action_iff hs loss_continuous loss_nonneg,
    order_iff (Recorded.lower (L := wire) (Q := Q) hs) hb,
    table_orders Q ha (by decide : 0 < 2), Visible,
    ite_eq_left (by decide : Even 2)]
  refine and_congr ?_ Iff.rfl
  norm_num
  constructor <;> intro <;> linarith

end Exclusion

open SignPrediction Exclusion

/-- Preparing for the two menus is equivalent to preparing for one
asymmetric prediction price. This works for every menu size b ≥ 2. -/
theorem table_two_uses (ha : 0 < α) (hb : 2 ≤ b) (hc : 0 < c) (hn : c ≠ 1) :
    Predict α 1 Q ∧ Exclude α Q b ↔ Predict α c Q := by
  rw [equal_table ha, Exclusion.table_threshold ha hb, unequal_table ha hc hn, mixed]
  exact ⟨fun h => ⟨h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨by linarith [h.1], h.2.1⟩, h.1, h.2.2⟩⟩

theorem table_all_prices (ha : 0 < α) (q : Row 2 → Bool) :
    (∀ c > 0, Predict α c (Channel.ofDet q)) ↔ α ≤ 1 / 4 ∧ IsGate q := by
  rw [← mixed_iff]
  refine ⟨fun h => (unequal_table ha (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp
    (h 2 (by norm_num)), fun h c hc => ?_⟩
  exact (SignPrediction.table_threshold ha hc).mpr
    ⟨⟨by linarith [h.1], h.2.1⟩, Or.inr ⟨h.1, h.2.2⟩⟩

theorem table_prepared (ha : 0 < α) (q : Row 2 → Bool) (hb : 2 ≤ b) :
    Predict α 1 (Channel.ofDet q) ∧ Exclude α (Channel.ofDet q) b ↔
      α ≤ 1 / 4 ∧ IsGate q := by
  rw [table_two_uses ha hb (by norm_num : (0 : ℝ) < 2) (by norm_num),
    unequal_table ha (by norm_num : (0 : ℝ) < 2) (by norm_num), mixed_iff]

def reportFirst : Question := Channel.ofDet (fun w : Row 2 => w 0)

def reportAgreement : Question := Channel.ofDet (fun w : Row 2 => w 0 == w 1)

/-- An actual menu comparison, at the harmonic boundary for the second moment. -/
theorem three_questions (hb : 2 ≤ b) :
    (Predict (1 / 4) 1 reportFirst ∧ ¬ Exclude (1 / 4) reportFirst b) ∧
    (¬ Predict (1 / 4) 1 reportAgreement ∧ Exclude (1 / 4) reportAgreement b) ∧
    (Predict (1 / 4) 1 (Channel.ofDet gate) ∧ Exclude (1 / 4) (Channel.ofDet gate) b) := by
  have ha : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨?_, ?_, (table_prepared ha gate hb).mpr ⟨le_rfl, (mixed_iff _).mp gate_mixed⟩⟩
  · rw [equal_table ha, Exclusion.table_threshold ha hb]
    norm_num [reportFirst, linear, quadratic, Channel.ofDet]
  rw [equal_table ha, Exclusion.table_threshold ha hb]
  norm_num [reportAgreement, linear, quadratic, Channel.ofDet]

end Rati.SLT.DiscountProbe.FreshPanel
