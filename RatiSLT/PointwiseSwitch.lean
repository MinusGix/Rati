/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MonotoneSwitch
import RatiSLT.OptimalDisagreement

/-! # From average disagreement to pointwise error

If the probability of predicting low is monotone, its value at
a fraction below the cutoff is a lower bound on the interval
up to the cutoff. The other side uses the high prediction.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

theorem error_floor {m : ℝ → ℝ} {u v : ℝ} (hm : Continuous m) (hn : ∀ y, 0 ≤ m y)
    (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) (he : ∀ y ∈ Icc u v, r ≤ m y) :
    (v - u) * r ≤ ∫ y in a..b, m y := by
  have ht := intervalIntegral.integral_mono_on (μ := volume) huv intervalIntegrable_const
    (hm.intervalIntegrable _ _) he
  rw [intervalIntegral.integral_const, smul_eq_mul] at ht
  exact ht.trans (intervalIntegral.integral_mono_interval hu huv hv
    (.of_forall hn) (hm.intervalIntegrable _ _))

theorem left_point (hc : ∀ i, Continuous fun u => P u i)
    (hm : Monotone fun v => miss (P v) f) (hz : z ≤ 1) (hx : x.val ≤ z) :
    (z - x.val) * miss (P x) f ≤ leftError P f z := by
  refine error_floor (miss_at hc f) (fun _ => miss_nonneg _ _) x.property.1 le_rfl hx ?_
  intro y hy
  have hv : y ∈ Icc (0 : ℝ) 1 := ⟨x.property.1.trans hy.1, hy.2.trans hz⟩
  unfold atFraction
  rw [projIcc_of_mem _ hv]
  exact hm (show x ≤ ⟨y, hv⟩ from hy.1)

theorem right_point (hc : ∀ i, Continuous fun u => P u i)
    (hm : Antitone fun v => accept (P v) f) (hz : 0 ≤ z) (hx : z ≤ x.val) :
    (x.val - z) * accept (P x) f ≤ rightError P f z := by
  refine error_floor (accept_at hc f) (fun _ => accept_nonneg _ _) le_rfl x.property.2 hx ?_
  intro y hy
  have hv : y ∈ Icc (0 : ℝ) 1 := ⟨hz.trans hy.1, hy.2.trans x.property.2⟩
  unfold atFraction
  rw [projIcc_of_mem _ hv]
  exact hm (show (⟨y, hv⟩ : unitInterval) ≤ x from hy.2)

theorem Optimal.pointwise (hf : Optimal P f B U w) (hc : ∀ i, Continuous fun u => P u i)
    (hb : 0 < B) (hu : 0 ≤ U) (hw : w ∈ Ioc (0 : ℝ) 1) (ho : Ordered P)
    (hz : z ∈ Icc (0 : ℝ) 1) (x : unitInterval) :
    cutRisk P f z x ≤ disagreement P f z := by
  rw [disagreement]
  rcases le_total x.val z with hx|hx
  · rw [cutRisk_miss_left _ _ _ hx]
    exact le_add_of_le_of_nonneg (left_point hc (hf.miss_mono hc hb hu hw ho) hz.2 hx)
      (rightError_nonneg _ _ hz.2)
  rw [cutRisk_miss_right _ _ _ hx, ← eq_sub_of_add_eq (accept_add_miss (P x) f)]
  exact le_add_of_nonneg_of_le (leftError_nonneg _ _ hz.1)
    (right_point hc (hf.accept_anti hc hb hu hw ho) hz.1 hx)

end Rati.SLT.Switch
