/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SilenceRisk

/-!
# Bounding every payoff gap by the binary guessing gap
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math
variable {Z : Type*} [Fintype Z] [Nonempty Z] (u : Bool → Z → ℝ)
  (s : Bool → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1)

namespace Regret

def cost (x : Bool) (z : Z) := finMax (u x) - u x z

theorem nonneg (x z) : 0 ≤ cost u x z := sub_nonneg.mpr (le_finMax _ _)

theorem bound (x z) : cost u x z ≤ finMax (u x) - finMin (u x) :=
  sub_le_sub_left (finMin_le _ _) _

def silent := finMin fun z => s false * cost u false z + s true * cost u true z

include hs in
theorem silent_nonneg : 0 ≤ silent u s := by
  refine le_finMin_iff.mpr fun z => add_nonneg ?_ ?_ <;>
    exact mul_nonneg (hs _).1 (nonneg _ _ _)

theorem reply :
    ∃ d, (disclosure s hs).payoff u d =
      finMax (u false) + finMax (u true) - silent u s := by
  choose g h using fun x => finMax_exists (u x)
  obtain ⟨a,k⟩ := finMin_exists (fun z => s false * cost u false z + s true * cost u true z)
  refine ⟨fun w => w.elim a g,?_⟩
  rw [silent,k]
  simp only [payoff,score,ProbDist.expect,Fintype.sum_option,Fintype.sum_bool,
    disclosure_none,disclosure_some,cost,h]
  simp
  ring

include hs in
theorem silent_bound (x : Bool) :
    silent u s ≤ s x * (finMax (u x) - finMin (u x)) := by
  obtain ⟨i,f⟩ := finMax_exists (u false)
  obtain ⟨j,g⟩ := finMax_exists (u true)
  have p : silent u s ≤ s true * (finMax (u true) - finMin (u true)) := by
    have t := finMin_le (fun z => s false * cost u false z + s true * cost u true z) i
    rw [show cost u false i = 0 by rw [cost,f,sub_self],mul_zero,zero_add] at t
    exact t.trans (mul_le_mul_of_nonneg_left (bound u true i) (hs true).1)
  have q : silent u s ≤ s false * (finMax (u false) - finMin (u false)) := by
    have t := finMin_le (fun z => s false * cost u false z + s true * cost u true z) j
    rw [show cost u true j = 0 by rw [cost,g,sub_self],mul_zero,add_zero] at t
    exact t.trans (mul_le_mul_of_nonneg_left (bound u false j) (hs false).1)
  cases x
  · exact q
  exact p

include hs in
theorem max_silent :
    (s false + s true) * silent u s ≤ s false * s true * spread u := by
  rw [spread,Fintype.sum_bool]
  linarith only [mul_le_mul_of_nonneg_left (silent_bound u s hs true) (hs false).1,
    mul_le_mul_of_nonneg_left (silent_bound u s hs false) (hs true).1]

private theorem regret (K : Channel Bool Z ℝ) (x : Bool) :
    (∑ z, K x z * cost u x z) = finMax (u x) - (K x).expect (u x) := by
  simp only [cost,ProbDist.expect,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    ProbDist.sum_eq_one,one_mul]

include hs in
theorem lower (K : Channel Bool Z ℝ) :
    overlap s K * silent u s ≤
      s false * s true * (finMax (u false) + finMax (u true) - K.score u) := by
  have t (z : Z) : min (s true * K false z) (s false * K true z) * silent u s ≤
      s false * s true * (K false z * cost u false z + K true z * cost u true z) := by
    let a := s true * K false z
    let b := s false * K true z
    have p := mul_nonneg (hs true).1 ((K false).nonneg z)
    have q := mul_nonneg (hs false).1 ((K true).nonneg z)
    have v := mul_le_mul_of_nonneg_left
      (finMin_le (fun j => s false * cost u false j + s true * cost u true j) z)
      (le_min p q)
    refine v.trans ?_
    rw [mul_add,mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left a b)
        (mul_nonneg (hs false).1 (nonneg u false z))).trans_eq (by unfold a; ring))
      ((mul_le_mul_of_nonneg_right (min_le_right a b)
        (mul_nonneg (hs true).1 (nonneg u true z))).trans_eq (by unfold b; ring))
  have k := Finset.sum_le_sum (s := Finset.univ) fun z _ => t z
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,regret,regret] at k
  rw [overlap,score,Fintype.sum_bool]
  exact k.trans_eq (by ring)

include hs in
theorem simulate (K : Channel Bool Z ℝ) (p : 0 < s false * s true)
    {ε : ℝ} (e : 0 ≤ ε) (b : s false * s true ≤ overlap s K + ε * (s false + s true)) :
    ∃ d, K.score u ≤ (disclosure s hs).payoff u d + ε * spread u := by
  obtain ⟨d,r⟩ := reply u s hs
  refine ⟨d,?_⟩
  rw [r]
  apply le_of_mul_le_mul_left _ p
  linarith only [lower u s hs K,mul_le_mul_of_nonneg_left (max_silent u s hs) e,
    mul_le_mul_of_nonneg_right b (silent_nonneg u s hs)]

end Regret

end Rati.Learning.Channel
