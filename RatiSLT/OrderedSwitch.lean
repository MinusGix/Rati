/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SwitchGain
import RatiSLT.ThresholdErrors

/-! # Ordering the gain of a prediction

Compare two observations at the oracle switch. On both
sides of the switch the change in relative likelihood has
the same sign as the change in the cost difference.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

def gainCross (P : unitInterval → ProbDist A ℝ) (i j : A) (x v : unitInterval) :=
  P x j * ((x.val - v.val) * P v i) - P x i * ((x.val - v.val) * P v j)

theorem gainCross_pos (h : Before P i j) (hy : y ≠ x) : 0 < gainCross P i j x y := by
  unfold gainCross
  rcases lt_or_gt_of_ne hy with ht|ht
  · have hu := mul_pos (sub_pos.mpr (show y.val < x.val from ht)) (sub_pos.mpr (h y x ht))
    linarith only [hu]
  have hu := mul_pos (sub_pos.mpr (show x.val < y.val from ht)) (sub_pos.mpr (h x y ht))
  linarith only [hu]

theorem gainCross_integral (hc : ∀ i, Continuous fun u => P u i)
    (h : Before P i j) (hx : 0 < x.val) :
    0 < ∫ v, gainCross P i j x v := by
  have hh : Continuous (gainCross P i j x) := by
    unfold gainCross
    fun_prop
  have ht : (0 : unitInterval) < x := hx
  have hn (v : unitInterval) : 0 ≤ gainCross P i j x v := by
    rcases eq_or_ne v x with rfl|hv
    · simp [gainCross]
    exact (gainCross_pos h hv).le
  rw [integral_unit]
  refine lt_of_eq_of_lt (by simp : (0 : ℝ) = ∫ _ in (0 : ℝ)..1, (0 : ℝ))
    (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuous_const.continuousOn (hh.comp continuous_projIcc).continuousOn
      (fun _ _ => hn _) ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩)
  rw [projIcc_of_mem _ (left_mem_Icc.mpr zero_le_one)]
  exact gainCross_pos h ht.ne

theorem gain_order (hc : ∀ i, Continuous fun u => P u i)
    (h : Before P i j) (hb : 0 < B) (hu : 0 ≤ U) (hx : 0 < x.val) :
    P x i * gain P B U x.val j < P x j * gain P B U x.val i := by
  have ht : (0 : unitInterval) < x := hx
  have hh := gainCross_integral hc h hx
  have hi (a b : A) : Integrable (fun v : unitInterval =>
      P x a * ((x.val - v.val) * P v b)) volume := by
    exact (show Continuous (fun v : unitInterval => P x a * ((x.val - v.val) * P v b))
      by fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold gainCross at hh
  rw [integral_sub (hi j i) (hi i j), integral_const_mul, integral_const_mul] at hh
  have h₀ := mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hu))
    (sub_nonneg.mpr (h 0 x ht).le)
  unfold gain
  linarith only [h₀, mul_pos hb hh]

end Rati.SLT.Switch
