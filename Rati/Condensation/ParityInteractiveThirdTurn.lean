/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveWidthGap
import Rati.Condensation.ParityTrialCosts
import Rati.Condensation.ParityMarkBounds

/-!
# Exact price of two messages for a prescribed ternary law
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.ThirdTurn
open Real Set Priority Local Parallel TwoReader Rati.Condensation.Bracket

/-- The flip rate and both copies of the same independent mask. -/
def source : Noise := ⟨1/8,by norm_num,by norm_num⟩

def weight : Option Bool → ℝ
  | none => 1/128
  | some false => 22/128
  | some true => 105/128

private theorem positive : ∀ i, 0 < weight i := by
  rintro (_ | (_ | _)) <;> norm_num [weight]

def mask : Law (Option Bool) where
  p := {
    prob := weight
    nonneg := fun i => (positive i).le
    sum_eq_one := by norm_num [Fintype.sum_option,Fintype.sum_bool,weight] }
  pos := positive

def small (k : Option Bool) := k.isNone
def regular (k : Option Bool) := k == some false

theorem early : mask.mass small true = 1 / 128 := by
  norm_num [Law.mass,Fintype.sum_option,Fintype.sum_bool,small,mask,weight]

theorem later : mask.mass regular true = 11 / 64 := by
  norm_num [Law.mass,Fintype.sum_option,Fintype.sum_bool,regular,mask,weight]

abbrev report := Bool × Option Bool

abbrev axis := Axis.ofMask mask

/-- Below 1/4, a mark can only use the small and regular atoms. -/
theorem spectrum (u : report → Bool) (r : Bool) :
    rate axis u r = 0 ∨ rate axis u r = 1 / 128 ∨ rate axis u r = 11 / 64 ∨
      rate axis u r = 23 / 128 ∨ 1 / 4 ≤ rate axis u r := by
  rw [axis,rate_ofMask,onBit,Law.mass,Fintype.sum_option,Fintype.sum_bool]
  cases u (r,none) <;> cases u (r,some true) <;> cases u (r,some false) <;>
    norm_num [mask,weight]

theorem gap (z : ℝ) (h : Width axis z) : z ≤ 1 / 64 ∨ 11 / 64 ≤ z := by
  obtain ⟨_,u,rfl⟩ := h
  have d (r : Bool) : rate axis u r ≤ 1 / 128 ∨ 11 / 64 ≤ rate axis u r := by
    rcases spectrum u r with k|k|k|k|k
    · exact Or.inl (by linarith only [k])
    · exact Or.inl k.le
    · exact Or.inr k.ge
    · exact Or.inr (by linarith only [k])
    exact Or.inr (by linarith only [k])
  unfold width
  rcases d false with e|e
  · rcases d true with f|f
    · left
      linarith only [e,f]
    exact Or.inr (f.trans (le_add_of_nonneg_left (rate_mem _ _ _).1))
  exact Or.inr (e.trans (le_add_of_nonneg_right (rate_mem _ _ _).1))

def price := side source.p (11/64)

theorem sample : source.p = ((1/8 : ℚ) : ℝ) := by norm_num [source]

theorem exact_rat (q : ℚ) : Holds ⟨q,q⟩ q := ⟨le_rfl,le_rfl⟩

private theorem estimates :
    Priority.left source.p (11/64) (11/64) ≤ price ∧ joint source.p (11/64) (11/64) ≤ price ∧
    0.2635 < price ∧ price < 0.2636 ∧ price ≤ binEntropy source.p ∧
    price ≤ Priority.left source.p (1/64) (1/4) ∧ price ≤ Priority.left source.p (1/64) 1 ∧
    price ≤ joint source.p (1/64) (1/4) := by
  have y : (11/64 : ℚ) ∈ Ioo 0 1 := by decide +kernel
  obtain ⟨p,q,r,_⟩ := Trial.cost_estimates sample y y
  obtain ⟨u,_,v,_⟩ := Trial.cost_estimates sample
    (show (1/64 : ℚ) ∈ Ioo 0 1 by decide +kernel) (show (1/4 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have t := binary_spec (Trial.noise_mem sample)
  have b := t.scale (k := 1 - 1/64/2) (by decide +kernel)
  have e := q.lt b (by decide +kernel)
  unfold price
  rw [bit_reply]
  rw [sample]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using (p.lt q (by decide +kernel)).le
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using (r.lt q (by decide +kernel)).le
  · have f := (exact_rat 0.2635).lt q (by decide +kernel)
    norm_num at f ⊢
    exact f
  · have f := q.lt (exact_rat 0.2636) (by decide +kernel)
    norm_num at f ⊢
    exact f
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using (q.lt t (by decide +kernel)).le
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (q.lt u (by decide +kernel)).le
  · simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using e.le
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (q.lt v (by decide +kernel)).le

theorem bracket : 0.2635 < price ∧ price < 0.2636 := ⟨estimates.2.2.1,estimates.2.2.2.1⟩

/-- A full comparison with every pair of public messages, in either
order and with arbitrary decodable private records. -/
theorem minimum :
    IsLeast (maxExcess '' (protocol 2).available source mask mask) price := by
  obtain ⟨a,j,_,_,h,u,k,v⟩ := estimates
  have m : Weak.HasEvent mask (11/64) := ⟨_,later⟩
  constructor
  · have r := Protocol.monotone (P := Dialogue.protocol) (Q := protocol 2)
      (fun w => exchange w) (Dialogue.marks source m m)
    refine ⟨_,r,?_⟩
    change max (max (Priority.left _ _ _) price) (joint _ _ _) = price
    rw [max_eq_right a,max_eq_left j]
  rintro _ ⟨z,hz,rfl⟩
  refine on_source ?_ hz
  intro A _ f g
  rcases Transcript.two.mp g with e|e
  · exact width_gap gap (by norm_num) (by norm_num) (by norm_num) le_rfl h u k v e
  exact (width_gap gap (by norm_num) (by norm_num) (by norm_num) le_rfl h u k v e).trans_eq
    (Axis.cost_swap source _ _ f)

end Rati.Condensation.NoisyParity.Masks.Interactive.ThirdTurn
