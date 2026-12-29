/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.RetainedValue
import RatiSLT.ModelEffectPhase

/-! # One quantity governing both limits of relative regret

Keep the sum of the two moment errors before capping it at one.
Its vanishing and divergence characterize perfect learning and
complete loss of value. A compact interval in between keeps the
fraction of risk remaining away from both endpoints.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Real Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {i : ℕ}
open ModelEffect

def uncappedRate (c a b : ℝ) := a + spreadPenalty c * b

theorem penalty_ratio (hc : 0 < c) :
    4 * spreadPenalty c ≤ priceRatio c ∧ priceRatio c ≤ 1 + 4 * spreadPenalty c := by
  rw [priceRatio, spreadPenalty, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rcases le_total 1 c with h | h
  · have hh := inv_le_one_of_one_le₀ h
    rw [max_eq_left (hh.trans h), abs_of_nonneg (sub_nonneg.mpr (hh.trans h))]
    constructor <;> linarith only [hh, inv_pos.mpr hc]
  have hh := (one_le_inv₀ hc).mpr h
  rw [max_eq_right (h.trans hh), abs_of_nonpos (sub_nonpos.mpr (h.trans hh))]
  constructor <;> linarith only [h, hc]

theorem uncapped_compare (hc : 0 < c) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    uncappedRate c a b ≤ 1 + priceRatio c * b ∧
      priceRatio c * b ≤ 1 + 4 * uncappedRate c a b := by
  have hh := penalty_ratio hc
  unfold uncappedRate
  constructor
  · exact add_le_add ha.2 (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (spreadPenalty_nonneg c) (by norm_num : (1 : ℝ) ≤ 4)).trans hh.1)
      hb.1)
  linarith only [mul_le_mul_of_nonneg_right hh.2 hb.1, hb.2, ha.1]

theorem uncapped_diverges (hc : ∀ᶠ n in atTop, 0 < C n)
    (hA : ∀ᶠ n in atTop, A n ∈ Icc (0 : ℝ) 1) (hB : ∀ᶠ n in atTop, B n ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => uncappedRate (C n) (A n) (B n)) atTop atTop ↔
    Tendsto (fun n => priceRatio (C n) * B n) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro r
    filter_upwards [hc, hA, hB, h.eventually (eventually_ge_atTop (1 + r))]
      with i hi ha hb hh
    linarith only [hh, (uncapped_compare hi ha hb).1]
  intro h
  apply tendsto_atTop.2
  intro r
  filter_upwards [hc, hA, hB, h.eventually (eventually_ge_atTop (1 + 4 * r))]
    with i hi ha hb hh
  linarith only [hh, (uncapped_compare hi ha hb).2]

theorem risk_transition (hi : BoundedInfo S) (hm : ∀ i, 2 ≤ S.m i)
    (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2)
    (hs : ∃ i, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0) (hc : ∀ᶠ n in atTop, 0 < C n) :
    Transition atTop (fun n => relative S n (C n))
      (fun n => uncappedRate (C n) (S.orderScale 1 n) (S.orderScale 2 n)) := by
  have ht (k : ℕ) : ∀ᶠ i in atTop, S.orderScale k i ∈ Icc (0 : ℝ) 1 :=
    .of_forall fun i => ⟨(S.orderScale_pos _ _).le, S.orderScale_le _ _⟩
  exact ⟨(relative_price_rate hi h₁ h₂ hc).tendsto_zero_iff.trans
    (tendsto_min_zero_iff one_pos), (full_value_loss hi hm h₁ h₂ hs hc).trans
      (uncapped_diverges hc (ht 1) (ht 2)).symm⟩

theorem risk_interior (hi : BoundedInfo S) (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2)
    (hs : ∃ i, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0) (hc : ∀ᶠ n in atTop, 0 < C n)
    (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ᶠ n in atTop, uncappedRate (C n) (S.orderScale 1 n) (S.orderScale 2 n) ∈ Icc a b) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, relative S n (C n) ∈ Icc ε (1 - ε) := by
  obtain ⟨K, hK, hl⟩ := uniform_price_bounds hi h₁ h₂
  have hh : ∀ᶠ n in atTop, priceRatio (C n) * S.orderScale 2 n ≤ 1 + 4 * b := by
    filter_upwards [hc, hu] with n hn ht
    have he (k) : S.orderScale k n ∈ Icc (0 : ℝ) 1 :=
      ⟨(S.orderScale_pos _ _).le, S.orderScale_le _ _⟩
    exact (uncapped_compare hn (he 1) (he 2)).2.trans (by gcongr; exact ht.2)
  obtain ⟨t, ht, hv⟩ := value_at_boundary h₁ h₂ hs hc (by positivity : 0 < 1 + 4 * b) hh
  refine ⟨min (min 1 a / K) t, by positivity, ?_⟩
  filter_upwards [hc, hu, hv] with n hn hu' hv'
  refine ⟨(min_le_left _ _).trans ?_, hv'.trans (sub_le_sub_left (min_le_right _ _) _)⟩
  rw [div_le_iff₀ hK, mul_comm]
  exact (min_le_min le_rfl hu'.1).trans (hl _ _ hn).2

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
