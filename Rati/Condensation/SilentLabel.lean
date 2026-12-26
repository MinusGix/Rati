/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DensityBound

/-!
# Near independence forces a rare label to be usual for some report

For a record to beat silence, the labels other than a given reference
label must have high total conditional probability in some row or
column. The penalty for departing from independence is the square
root of the excess in the density ratio.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X Y S : Type} [Fintype E] (μ : Law E)
  (s : E → S) (x : E → X) (y : E → Y)

open Classical in
/-- A label's contribution to a lower bound on the joint cost
minus the cost of a constant message. -/
private def balance (z : S) :=
  μ.mass s z - μ.p.expect (fun e => if s e = z then
    μ.posterior s x (x e) z * μ.posterior s y (y e) z else 0) / μ.mass s z

open Classical in
private theorem total_balance :
    ∑ z ∈ Finset.univ.image s, balance μ s x y z ≤ μ.given s x + μ.given s y - μ.H s := by
  classical
  have one : ∑ z ∈ Finset.univ.image s, μ.mass s z = 1 := by
    simpa [μ.p.sum_eq_one] using μ.group s (fun _ => 1)
  rw [given_log,given_log,H]
  simp only [balance,Finset.sum_sub_distrib,one,ProbDist.expect,Finset.sum_div]
  rw [Finset.sum_comm,← μ.p.sum_eq_one,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [Finset.sum_eq_single (s e)]
  · let a := μ.posterior s x (x e) (s e)
    let b := μ.posterior s y (y e) (s e)
    let p := μ.mass s (s e)
    have ha : 0 < a := μ.posterior_pos s x e
    have hb : 0 < b := μ.posterior_pos s y e
    have hp : 0 < p := μ.mass_pos s e
    have h := log_le_sub_one_of_pos (div_pos (mul_pos ha hb) hp)
    rw [log_div (mul_pos ha hb).ne' hp.ne',log_mul ha.ne' hb.ne'] at h
    rw [ite_eq_left rfl]
    change μ.p e - μ.p e * (a*b)/p ≤ μ.p e*(-log a) + μ.p e*(-log b) - μ.p e*(-log p)
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left h (μ.p.nonneg e)]
  · intro z _ ne
    simp [Ne.symm ne]
  · simp

variable {μ x y} {K : ℝ}

private theorem at_any_label (h : μ.DensityBound x y K) (e : E) :
    (1-K) * μ.mass s (s e) ≤ balance μ s x y (s e) := by
  classical
  have a := h.product (fun i => μ.posterior s x i (s e)) (fun j => μ.posterior s y j (s e))
    (μ.posterior_nonneg s _ x) (μ.posterior_nonneg s _ y)
  simp only [Function.comp_def,posterior_mean] at a
  unfold balance
  rw [le_sub_comm,div_le_iff₀ (μ.mass_pos s e)]
  refine (μ.p.expect_mono (g := fun w =>
    μ.posterior s x (x w) (s e)*μ.posterior s y (y w) (s e)) ?_).trans ?_
  · intro w
    split
    · exact le_rfl
    exact mul_nonneg (μ.posterior_nonneg _ _ _ _) (μ.posterior_nonneg _ _ _ _)
  linarith only [a]

private theorem complement_product (h : μ.DensityBound x y K) (z : S) :
    μ.p.expect (fun e => μ.posterior s x (x e) z * μ.posterior s y (y e) z) ≤
      1-2*(1-μ.mass s z) + K*(1-μ.mass s z)^2 := by
  have a := h.product (fun i => 1-μ.posterior s x i z) (fun j => 1-μ.posterior s y j z)
    (fun _ => sub_nonneg.mpr (μ.posterior_le_one _ _ _ _))
    (fun _ => sub_nonneg.mpr (μ.posterior_le_one _ _ _ _))
  simp only [Function.comp_def,sub_mul,mul_sub,mul_one,one_mul,ProbDist.expect_sub,
    ProbDist.expect_const,posterior_mean] at a
  linarith only [a]

private theorem at_reference (h : μ.DensityBound x y K) (e : E)
    (vary : ∃ w, s w ≠ s e)
    (high : ∀ w, s w ≠ s e → K - 1 <
      μ.posterior s x (x w) (s e) * μ.posterior s y (y w) (s e)) :
    K-1 < balance μ s x y (s e) - (1-K)*μ.mass s (s e) := by
  classical
  let z := s e
  let f := fun w => μ.posterior s x (x w) z * μ.posterior s y (y w) z
  have t : μ.p.expect (fun w => if s w = z then f w else 0) +
      (K-1)*(1-μ.mass s z) < μ.p.expect f := by
    obtain ⟨d,hd⟩ := vary
    nth_rw 2 [← μ.p.sum_eq_one]
    rw [ProbDist.expect,ProbDist.expect,mass,← Finset.sum_sub_distrib,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum _ ⟨d,Finset.mem_univ _,?_⟩
    · intro w _
      by_cases a : s w = z
      · simp [a]
      simp only [ite_eq_right a,mul_zero,zero_add,sub_zero]
      rw [mul_comm (K-1)]
      exact mul_le_mul_of_nonneg_left (high w a).le (μ.p.nonneg w)
    · have ne : s d ≠ z := hd
      simp only [ite_eq_right ne,mul_zero,zero_add,sub_zero]
      rw [mul_comm (K-1)]
      exact mul_lt_mul_of_pos_left (high d hd) (μ.pos d)
  have b : μ.p.expect f ≤ 1-2*(1-μ.mass s z) + K*(1-μ.mass s z)^2 :=
    complement_product s h z
  rw [lt_sub_iff_add_lt,balance,lt_sub_comm,div_lt_iff₀ (μ.mass_pos s e)]
  unfold f z at t b
  linarith only [t,b]

/-- For any reference label that occurs, some other outcome has a
small product of the two readers' posterior probabilities of that
label. The shared record can have arbitrary hidden randomness. -/
theorem DensityBound.small_product (h : μ.DensityBound x y K)
    (cheap : μ.given s x + μ.given s y ≤ μ.H s) (e : E) (vary : ∃ w, s w ≠ s e) :
    ∃ w, s w ≠ s e ∧ μ.posterior s x (x w) (s e) * μ.posterior s y (y w) (s e) ≤ K-1 := by
  classical
  by_contra! high
  let A := Finset.univ.image s
  have hit : s e ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have a := Finset.single_le_sum
    (f := fun z => balance μ s x y z - (1-K)*μ.mass s z)
    (fun z hz => by
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
      exact sub_nonneg.mpr (at_any_label s h v)) hit
  have one : ∑ z ∈ A, μ.mass s z = 1 := by
    simpa [A,μ.p.sum_eq_one] using μ.group s (fun _ => 1)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,one] at a
  have b := (at_reference s h e vary high).trans_le a
  unfold A at b
  linarith only [b,total_balance μ s x y,cheap]

end Rati.Condensation.Law
