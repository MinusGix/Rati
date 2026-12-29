/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RelevantScale

/-! # When one moment determines the fixed-menu regret rate

For fixed power-law panels it is the highest relevant degree if
every relevant degree has long enough records. One hidden degree
makes the rate constant, even if all higher terms are visible.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Asymptotics Rati.Math
local instance : Nonempty Population := ⟨neutral⟩
variable {B : Type*} [Fintype B] [Nonempty B] {t : ℝ}
variable {d : ℕ} {v : B → Polynomial ℝ} {V : ℕ → B → Polynomial ℝ}
variable {j k : ℕ}

/-- At a fixed menu, it suffices to control the slowest of the
relevant degrees. The time-zero scale sums the absolute values
of the nonconstant coefficients. -/
theorem Schedule.menu_by_slowest (S : Schedule) (d n : ℕ)
    (h : ∀ j, RelevantDegree v j → S.orderScale j n ≤ S.orderScale k n) :
    S.polynomialMenu d n v ≤ S.orderScale k n * S.polynomialMenu d 0 v := by
  unfold Schedule.polynomialMenu
  rw [← finMax_mul_nonneg (S.orderScale_pos _ _).le]
  apply finMax_mono
  rintro ⟨a, b⟩
  dsimp only
  split
  · rename_i he
    unfold Schedule.polynomialScale
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Schedule.orderScale_zero, mul_one, mul_comm (S.orderScale k n)]
    by_cases hn : (v a).coeff (i.val + 1) = (v b).coeff (i.val + 1)
    · simp [hn]
    exact mul_le_mul_of_nonneg_left (h _ ⟨Nat.succ_pos _, a, he.1, b, he.2, hn⟩)
      (abs_nonneg _)
  rw [mul_zero]

theorem PreciseThrough.slowest (h : PreciseThrough S d) (hv : MenuDegree v d)
    (hk : RelevantDegree v k)
    (hm : ∀ n j, RelevantDegree v j → S.orderScale j n ≤ S.orderScale k n) :
    (fun n => S.regretRisk n (polynomialUtility v)) =Θ[atTop] S.orderScale k := by
  obtain ⟨c, hc, hl⟩ := hk.lower (menuDegree_iff.mp hv _ hk)
  apply (h.fixed_regret hv).trans
  apply theta_bounds (a := S.polynomialMenu d 0 v) (b := c⁻¹)
    (.of_forall fun _ => S.polynomialMenu_nonneg _ _ _)
    (.of_forall fun _ => (S.orderScale_pos _ _).le)
  refine .of_forall fun n => ?_
  rw [mul_comm (S.polynomialMenu d 0 v), le_inv_mul_iff₀ hc]
  exact ⟨S.menu_by_slowest d n (hm n), hl S n⟩

theorem PreciseThrough.highest (h : PreciseThrough S k) (hv : MenuDegree v k)
    (hk : RelevantDegree v k) (hw : ∀ j, RelevantDegree v j → ∀ i, width j ≤ S.m i) :
    (fun n => S.regretRisk n (polynomialUtility v)) =Θ[atTop] S.orderScale k :=
  h.slowest hv hk fun n j hj =>
    S.orderScale_mono (menuDegree_iff.mp hv _ hj) (fun i _ => hw j hj i) n

theorem PreciseThrough.hidden (h : PreciseThrough S d) (hv : MenuDegree v d)
    (hk : RelevantDegree v k) (hm : ∀ i, S.m i < width k) :
    (fun n => S.regretRisk n (polynomialUtility v)) =Θ[atTop] fun _ => (1 : ℝ) := by
  have he : S.orderScale k = fun _ => 1 := funext (S.orderScale_hidden hm)
  rw [← he]
  exact h.slowest hv hk fun n j _ => by rw [he]; exact S.orderScale_le _ _

theorem no_relevant_regret (hv : ∀ k, ¬ RelevantDegree v k) (S : Schedule) (n : ℕ) :
    S.regretRisk n (polynomialUtility v) = 0 := by
  have hd : MenuDegree v 0 := menuDegree_iff.mpr fun k hk => (hv k hk).elim
  have ht : PreciseThrough S 0 := fun _ hk hk' => (hk.not_ge hk').elim
  obtain ⟨C, _, hu⟩ := ht.menu_upper (B := B)
  have he : S.polynomialMenu 0 n v = 0 := by
    simp [Schedule.polynomialMenu, Schedule.polynomialScale, finMax_const]
  have hh := hu n v hd
  rw [he, mul_zero] at hh
  have hc : ∀ a, Continuous fun μ => polynomialUtility v μ a :=
    fun _ => polynomialAverage_continuous _
  have ha : ∀ a, (mixtures Signal).Affine (fun μ => polynomialUtility v μ a) :=
    fun _ => polynomialAverage_affine _
  obtain ⟨t, hs⟩ := stableFraction_exists hc ha
  exact le_antisymm ((S.menu_bounds n hc ha hs).2.trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hh))
    (((S.pooledFamily n).optimalRisk_nonneg (bounded_regret hc) (Measure.dirac neutral)).trans
      ((S.pooledFamily n).le_worstRisk (bounded_regret hc) _))

end Rati.SLT.DiscountProbe.FreshPanel
