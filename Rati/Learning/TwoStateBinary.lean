/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateThreeActions

/-!
# The exact restriction to two actions at a given prior

A binary action compares two affine functions of the likelihoods.
After discarding a common baseline this is a scaled guessing game.
Scaling is limited by the available prior weight in each state.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ) {a b ε : ℝ} {w : Bool → ℝ}

def Binary (w : Bool → ℝ) (ε : ℝ) : Prop :=
  ∀ u : Bool → Bool → ℝ, (∀ x i, u x i ∈ Icc 0 (w x)) → L.optimum u ≤ K.optimum u + ε

theorem binary_value (u : Bool → Bool → ℝ) :
    K.optimum u = u false false + u true false +
      gain K (u false true - u false false) (u true false - u true true) := by
  have h (y) : (finMax fun i => ∑ x, K x y * u x i) =
      K false y * u false false + K true y * u true false +
      max (K false y * (u false true - u false false) -
        K true y * (u true false - u true true)) 0 := by
    rw [finMax_bool,Fintype.sum_bool,Fintype.sum_bool,add_max]
    congr 1 <;> ring
  rw [optimum_sum]
  simp only [gain,h,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

theorem gain_neg (a b : ℝ) : gain K (-a) (-b) = gain K a b - a + b := by
  have f (y) : max (K false y * -a - K true y * -b) 0 =
      max (K false y * a - K true y * b) 0 - K false y * a + K true y * b := by
    rw [mul_neg,mul_neg]
    grind
  simp only [gain,f,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ProbDist.sum_eq_one,one_mul]

theorem gain_vanish (p : a ≤ 0) (q : 0 ≤ b) : gain K a b = 0 :=
  Finset.sum_eq_zero fun y _ => max_eq_right (sub_nonpos.mpr
    ((mul_nonpos_of_nonneg_of_nonpos ((K false).nonneg y) p).trans
      (mul_nonneg ((K true).nonneg y) q)))

theorem gain_of_signed (p : 0 ≤ ε)
    (h : ∀ a ∈ Icc 0 (w false), ∀ b ∈ Icc 0 (w true), gain L a b ≤ gain K a b + ε)
    (x : a ∈ Icc (-w false) (w false)) (y : b ∈ Icc (-w true) (w true)) :
    gain L a b ≤ gain K a b + ε := by
  have f (a b) (u : a ≤ 0) (v : 0 ≤ b) : gain L a b ≤ gain K a b + ε := by
    rw [gain_vanish K u v,gain_vanish L u v]
    simpa using p
  rcases le_total 0 a with r|r <;> rcases le_total 0 b with t|t
  · exact h a ⟨r,x.2⟩ b ⟨t,y.2⟩
  · have g := f (-a) (-b) (neg_nonpos.mpr r) (neg_nonneg.mpr t)
    rw [gain_neg,gain_neg] at g
    linarith only [g]
  · exact f a b r t
  have g := h (-a) ⟨neg_nonneg.mpr r,by linarith only [x.1]⟩
    (-b) ⟨neg_nonneg.mpr t,by linarith only [y.1]⟩
  rw [gain_neg,gain_neg] at g
  linarith only [g]

theorem binary_iff (p : ∀ i, 0 ≤ w i) :
    Binary K L w ε ↔ 0 ≤ ε ∧ ∀ a ∈ Icc 0 (w false), ∀ b ∈ Icc 0 (w true),
      gain L a b ≤ gain K a b + ε := by
  constructor
  · intro h
    have f (a) (x : a ∈ Icc 0 (w false)) (b) (y : b ∈ Icc 0 (w true)) :
        gain L a b ≤ gain K a b + ε := by
      let s := fun i : Bool => if i then a else b
      have t (i j) : guess s i j ∈ Icc 0 (w i) := by
        unfold guess
        split
        · cases i
          · exact x
          exact y
        exact ⟨le_rfl,p _⟩
      have r := h _ t
      rw [gain_guess,gain_guess] at r
      change gain L a b + b ≤ gain K a b + b + ε at r
      linarith only [r]
    exact ⟨by simpa [gain] using f 0 ⟨le_rfl,p _⟩ 0 ⟨le_rfl,p _⟩,f⟩
  rintro ⟨e,h⟩ u t
  rw [binary_value,binary_value,add_assoc (_ + _) (gain K _ _) ε]
  have m (i r s) : u i r - u i s ∈ Icc (-w i) (w i) :=
    ⟨by linarith only [(t i r).1,(t i s).2],by linarith only [(t i s).1,(t i r).2]⟩
  exact add_le_add_right (gain_of_signed K L e h (m _ _ _) (m _ _ _)) _

/-- Reciprocal of the largest affordable scale of a guessing
game at prior t, given positive state weights w. -/
def factor (w : Bool → ℝ) (t : ℝ) := max (t / w false) ((1 - t) / w true)

theorem factor_pos (p : ∀ i, 0 < w i) {t : ℝ} (v : t ∈ Icc 0 1) :
    0 < factor w t := by
  rcases v.1.eq_or_lt with rfl|u
  · exact lt_max_of_lt_right (div_pos (by norm_num) (p _))
  exact lt_max_of_lt_left (div_pos u (p _))

theorem binary_curve_iff (p : ∀ i, 0 < w i) :
    Binary K L w ε ↔ 0 ≤ ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, gap K L t ≤ factor w t * ε := by
  rw [binary_iff K L (fun i => (p i).le)]
  refine and_congr_right fun e => ⟨fun h t v => ?_,fun h a x b y => ?_⟩
  · have r := factor_pos p v
    have m (z : ℝ) (a : 0 ≤ z) (i) (l : z / w i ≤ factor w t) :
        (factor w t)⁻¹ * z ∈ Icc 0 (w i) :=
      ⟨mul_nonneg (inv_pos.mpr r).le a,(inv_mul_le_iff₀ r).mpr ((div_le_iff₀ (p i)).mp l)⟩
    have s := h _ (m _ v.1 false (le_max_left _ _))
      _ (m _ (sub_nonneg.mpr v.2) true (le_max_right _ _))
    rw [gain_scale _ _ _ _ (inv_pos.mpr r).le,gain_scale _ _ _ _ (inv_pos.mpr r).le,
      ← sub_le_iff_le_add',← mul_sub,inv_mul_le_iff₀ r] at s
    exact s
  rcases (add_nonneg x.1 y.1).eq_or_lt with f|f
  · simp [gain,show a = 0 by linarith only [f,x.1,y.1],
      show b = 0 by linarith only [f,x.1,y.1],e]
  let t := a / (a + b)
  have v : t ∈ Icc 0 1 :=
    ⟨div_nonneg x.1 f.le,div_le_one_of_le₀ (le_add_of_nonneg_right y.1) f.le⟩
  have m : (a + b) * t = a := mul_div_cancel₀ _ f.ne'
  have n : (a + b) * (1 - t) = b := by rw [mul_sub,m]; ring
  have l : (a + b) * factor w t ≤ 1 := by
    rw [factor,mul_max_of_nonneg _ _ f.le,← mul_div_assoc _ _ (w false),
      ← mul_div_assoc _ _ (w true),m,n]
    exact max_le ((div_le_one (p false)).mpr x.2) ((div_le_one (p true)).mpr y.2)
  have s := mul_le_mul_of_nonneg_left (h t v) f.le
  rw [gap,curve,curve,mul_sub,← gain_scale _ _ _ _ f.le,← gain_scale _ _ _ _ f.le,
    m,n,← mul_assoc] at s
  exact sub_le_iff_le_add'.mp (s.trans (mul_le_of_le_one_left e l))

end Rati.Learning.Channel.TwoState
