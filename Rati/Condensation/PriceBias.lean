/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.GrossMixture
import Rati.Condensation.CoalitionWords

/-!
# The downward bias of a fitted optimum

Learning an empirical law can reduce the gross price by at most
the loss of empirical entropy. This bounds the downward bias
of both the weighted and the worst-bill optimum.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative CountSimulation

variable {E X D : Type} [Fintype E] [Fintype D]
    (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) {t : ℝ}
    (n : ℕ) [NeZero n]

theorem empirical_bind : (μ.iid n).p.bind Law.empirical = μ.p := by
  classical
  ext i
  let f (a : E) : ℝ := if a = i then 1 else 0
  have eval (q : ProbDist E ℝ) : q.expect f = q i := by simp [f,expect,mul_ite]
  have h := empirical_unbiased μ n f
  simp_rw [eval] at h
  rw [bind_apply]
  exact h

variable [Nonempty D]

theorem gross_bias (a : 0 ≤ t) (w : ProbDist (Option Bool) ℝ) :
    n * (weightedGross x K t w μ.p -
       (μ.iid n).p.expect (fun z => weightedGross x K t w (Law.empirical z))) ∈
      Icc (0:ℝ) (Fintype.card E - 1 : ℝ) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (empirical_gross μ x K a w n)),?_⟩
  have d := (gross_jensen x K a w (μ.iid n).p Law.empirical).2
  simp only [expect_sub,empirical_bind,Weighted.entropy_eq μ.push_id,id_comp] at d
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (empirical_entropy μ n id).2
  linarith only [d]

theorem weighted_bias (a : 0 ≤ t) (w : ProbDist (Option Bool) ℝ) :
    |(μ.iid n).p.expect (fun z => n * weightedRate x K t w (Law.empirical z)) -
      n * weightedPrice μ x K t w| ≤ Fintype.card E - (1:ℝ) := by
  rw [abs_le]
  refine ⟨?_,by linarith only [empirical_weighted μ x K a w n]⟩
  have h := (gross_bias μ x K n a w).2
  rw [gross_positive] at h
  have l : (μ.iid n).p.expect (fun z => w.expect (profileBase x (Law.empirical z))) ≤
      w.expect (accountBase μ x) := by
    rw [expect_swap]
    exact w.expect_mono fun i => empirical_base μ x i
  simp only [weightedGross,expect_add] at h
  rw [expect_const_mul]
  linarith only [h,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) n)]

theorem weighted_le_design (a : 0 ≤ t) (w : ProbDist (Option Bool) ℝ) (P : ProbDist E ℝ) :
    weightedRate x K t w P ≤ designPrice x K t P := by
  obtain ⟨F,_,ν,p,e⟩ := realize P
  rw [weighted_mass x K t w ν p e,design_mass x K t ν p e]
  exact (worst_weighted _ _ _ a).2 ⟨w,rfl⟩

theorem empirical_floor (a : 0 ≤ t) :
    n * minimumPrice μ x K t ≤
      (μ.iid n).p.expect (fun z => n * designPrice x K t (Law.empirical z)) +
        (Fintype.card E - 1 : ℝ) := by
  obtain ⟨w,e⟩ := (worst_weighted μ x K a).1
  have l := (abs_le.mp (weighted_bias μ x K n a w)).1
  have v := (μ.iid n).p.expect_mono fun z =>
    mul_le_mul_of_nonneg_left (weighted_le_design x K a w (Law.empirical z))
      (Nat.cast_nonneg (α:=ℝ) n)
  rw [e] at l
  linarith only [l,v]

theorem minimum_one :
    minimumPrice μ x K 1 = singleRate μ x :=
  le_antisymm ((least_price μ x K zero_le_one).2 (region_one.mpr le_rfl))
    (floor_le (least_price μ x K zero_le_one).1)

theorem rate_floor :
    n * singleRate μ x ≤ (μ.iid n).p.expect (fun z => n * rate x (Law.empirical z)) +
      (Fintype.card E - 1 : ℝ) := by
  let L : Channel E Unit ℝ := ⟨fun _ => ProbDist.uniform⟩
  have h := empirical_floor μ x L n zero_le_one
  simpa only [design_empirical,rate_empirical,minimum_one] using h

end Rati.Condensation.TwoReader.Histogram
