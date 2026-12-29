/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinCriterion

/-!
# A lottery where a single fixed score is strictly suboptimal

Half of the readings are marked blanks. The other half report a
coin whose bias is half the desired bias. The sharp number of
readings per output is 10. Optimizing the uniform variance ratio
of a single unbiased score gives 31/3 instead.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.ErasedCoin
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

abbrev Bias := Set.Icc (-(1/4) : ℝ) (1/4)

def low : Bias := ⟨-(1/4), by constructor <;> norm_num⟩
def high : Bias := ⟨1/4, by constructor <;> norm_num⟩

def input : Channel Bias (Fin 3) ℝ where
  kernel x := {
    prob := ![1/2,1/4 + x.val/4,1/4 - x.val/4]
    nonneg := by
      intro i
      fin_cases i <;> simp <;> linarith [x.property.1, x.property.2]
    sum_eq_one := by simp [Fin.sum_univ_succ]; ring }

def output : Channel Bias Bool ℝ where
  kernel x := {
    prob := fun b => if b then 1/2 + x.val else 1/2 - x.val
    nonneg := by
      intro b
      cases b <;> simp <;> linarith [x.property.1, x.property.2]
    sum_eq_one := by simp; ring }

theorem affine : JointlyAffine input output := by
  intro x y t ht
  refine ⟨⟨_, convex_Icc _ _ x.property y.property (sub_nonneg.mpr ht.2)
    ht.1 (sub_add_cancel _ _)⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [input] <;> ring
  intro b
  cases b <;> simp [output] <;> ring

theorem variance (x : Bias) : 3/16 ≤ coinVar (output x true) := by
  simp [output,coinVar]
  nlinarith [x.property.1, x.property.2]

theorem covers : Covers input high := by
  intro i h
  fin_cases i <;> norm_num [input,high] at h

theorem necessary {r : ℝ} (h : Comparison input output r) : 10 ≤ r := by
  have hu := h.coin_bound affine (by norm_num : (0 : ℝ) < 3/16) variance covers high low
  norm_num [input, output, coinVar, high, low, weight, Fin.sum_univ_succ] at hu
  linarith

theorem input_difference (x y : Bias) : (input x).triangular (input y) =
    (x.val-y.val)^2 / (4 - (x.val+y.val)^2) := by
  have ha : 0 < 1/4 + x.val/4 + (1/4 + y.val/4) := by
    linarith [x.property.1,y.property.1]
  have hb : 0 < 1/4 - x.val/4 + (1/4 - y.val/4) := by
    linarith [x.property.2,y.property.2]
  have hc : 0 < 4 - (x.val+y.val)^2 := by
    nlinarith [show -(1/2) ≤ x.val+y.val by linarith [x.property.1,y.property.1],
      show x.val+y.val ≤ 1/2 by linarith [x.property.2,y.property.2]]
  simp [input, triangular, Rati.Math.Triangular.term, Fin.sum_univ_succ]
  field_simp (disch := linarith)
  ring

theorem output_difference (x y : Bias) : (output x).triangular (output y) =
    2 * (x.val-y.val)^2 / (1 - (x.val+y.val)^2) := by
  have ha : 0 < 1/2 + x.val + (1/2 + y.val) := by linarith [x.property.1,y.property.1]
  have hb : 0 < 1/2 - x.val + (1/2 - y.val) := by linarith [x.property.2,y.property.2]
  have hc : 0 < 1 - (x.val+y.val)^2 := by
    nlinarith [show -(1/2) ≤ x.val+y.val by linarith [x.property.1,y.property.1],
      show x.val+y.val ≤ 1/2 by linarith [x.property.2,y.property.2]]
  simp [output, triangular, Rati.Math.Triangular.term]
  field_simp (disch := linarith)
  ring

theorem sufficient : Comparison input output 10 := by
  intro x y
  have hs : (x.val+y.val)^2 ≤ 1/4 := by
    nlinarith [show -(1/2) ≤ x.val+y.val by linarith [x.property.1,y.property.1],
      show x.val+y.val ≤ 1/2 by linarith [x.property.2,y.property.2]]
  have ha : 0 < 4 - (x.val+y.val)^2 := by linarith
  have hb : 0 < 1 - (x.val+y.val)^2 := by linarith
  rw [input_difference, output_difference]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (x.val-y.val)) (sub_nonneg.mpr hs)]

/-- The sharp asymptotic price includes the endpoint and allows
irregular sample sizes. Both observations are compared as full
ordered samples, with the same unknown bias throughout. -/
theorem rate {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Vanishing input output M N ↔ AtLeast M N 10 := by
  let _ : Nonempty Bias := ⟨low⟩
  exact ⟨fun h => h.atLeast affine hn (fun _ _ => necessary),
    sufficient.sufficient affine (by norm_num) (by norm_num : (0 : ℝ) < 3/16) variance hn⟩

def Fixed (r : ℝ) :=
  ∃ f : Fin 3 → ℝ, (∀ x, (input x).expect f = output x true) ∧
    ∀ x, spread (input x) f ≤ r * coinVar (output x true)

/-- Every unbiased table has the form (u, 3-u, -1-u). At one
of the two endpoint biases its variance is at least 31/16. -/
theorem fixed_lower {r : ℝ} (h : Fixed r) : 31/3 ≤ r := by
  obtain ⟨f,hf,hs⟩ := h
  have ha := hf low
  have hb := hf high
  norm_num [input,output,expect,low,high,Fin.sum_univ_succ] at ha hb
  have h₁ : f 1 = 3 - f 0 := by linarith
  have h₂ : f 2 = -1 - f 0 := by linarith
  have h₃ := hs low
  have h₄ := hs high
  rw [spread, hf] at h₃ h₄
  norm_num [input,output,coinVar,expect,low,high,Fin.sum_univ_succ,h₁,h₂] at h₃ h₄
  linarith only [h₃,h₄,sq_nonneg (f 0 - 1/2)]

theorem fixed_iff {r : ℝ} : Fixed r ↔ 31/3 ≤ r := by
  refine ⟨fixed_lower,fun hr => ?_⟩
  let f : Fin 3 → ℝ := ![1/2,5/2,-3/2]
  have he (x : Bias) : (input x).expect f = output x true := by
    simp [input,output,expect,Fin.sum_univ_succ,f]
    ring
  refine ⟨f,he,fun x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr
    (le_trans (by norm_num : (0:ℝ) ≤ 3/16) (variance x)))
  rw [spread,he]
  simp [input,output,coinVar,expect,Fin.sum_univ_succ,f]
  nlinarith [x.property.1,x.property.2]

end Rati.Learning.SampleConversion.ErasedCoin
