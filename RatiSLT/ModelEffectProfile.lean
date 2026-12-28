/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ModelEffectLimit

/-! # Stability of the relative change in decision cost

Replacing the cost per unit of baseline probability with an asymptotic
equivalent gives vanishing absolute error, uniformly in the odds.
-/

noncomputable section
namespace Rati.SLT.ModelEffect
open Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {Y X S R U V : ι → ℝ} {q : ℝ}

theorem fraction_relative {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) :
    |fraction ρ a - fraction ρ b| ≤ |1 - a / b| * fraction ρ a := by
  have he : fraction ρ a - fraction ρ b =
      (1 - a / b) * (fraction ρ a * (1 - fraction ρ b)) := by
    rw [fraction_compl hρ hb]
    unfold fraction
    field_simp
    ring
  have hx := fraction_mem hρ ha
  have hy := fraction_mem hρ hb
  rw [he, abs_mul, abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hy.2))]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hx.1
    (sub_le_self _ hy.1)) (abs_nonneg _)

theorem fraction_difference {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) :
    |fraction ρ a - fraction ρ b| ≤ |1 - a / b| :=
  (fraction_relative ha hb hρ).trans
    (mul_le_of_le_one_right (abs_nonneg _) (fraction_mem hρ ha).2)

/-- Error relative to the target curve, including the zero-odds case. -/
def relativeError (z v u : ℝ) :=
  (1 + 2 * u) * z * (1 + |1 - v / z|) + |1 - v / z|

theorem Bounds.relative {x y s ρ u v : ℝ} (h : Bounds y x s ρ u) (hv : 0 < v)
    (he : (1 + 2 * u) * (y / s) ≤ 1) :
    |change y x - fraction ρ v| ≤ relativeError (y / s) v u * fraction ρ v := by
  have hz := div_pos h.base h.mass
  have hu := h.factor
  have hh := fraction_relative hv hz h.odds
  rw [abs_sub_comm] at hh
  have hf : fraction ρ (y / s) ≤ (1 + |1 - v / (y / s)|) * fraction ρ v := by
    linarith only [(abs_le.mp hh).2]
  have hd : |change y x - fraction ρ (y / s)| ≤
      (1 + 2 * u) * (y / s) * fraction ρ (y / s) := by
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
    linarith only [h.ge he]
  refine (abs_sub_le _ (fraction ρ (y / s)) _).trans ?_
  refine (add_le_add (hd.trans (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (by positivity) hz.le))) hh).trans_eq ?_
  unfold relativeError
  ring

theorem relativeError_zero (ht : Tendsto (fun i => (1 + 2 * U i) * Y i) L (𝓝 0))
    (he : Tendsto (fun i => Y i / V i) L (𝓝 1)) :
    Tendsto (fun i => relativeError (Y i) (V i) (U i)) L (𝓝 0) := by
  have hh := ((he.inv₀ one_ne_zero).const_sub 1).abs
  simp only [inv_one, sub_self, abs_zero, inv_div] at hh
  simpa only [zero_mul, add_zero, relativeError] using (ht.mul (hh.const_add 1)).add hh

/-- A common pair of baseline quantities y,s and a common evidence bound
suffice for a multiplicative approximation simultaneously for all odds. -/
theorem uniform_relative {A : ι → ℝ → ℝ}
    (h : ∀ᶠ i in L, ∀ ρ ≥ 0, Bounds (Y i) (A i ρ) (S i) ρ (U i))
    (ht : Tendsto (fun i => (1 + 2 * U i) * (Y i / S i)) L (𝓝 0))
    (hv : ∀ᶠ i in L, 0 < V i) (he : Tendsto (fun i => Y i / S i / V i) L (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ ρ ≥ 0,
      |change (Y i) (A i ρ) - fraction ρ (V i)| ≤ ε * fraction ρ (V i) := by
  have he' := relativeError_zero (Y := fun i => Y i / S i) ht he
  filter_upwards [h, hv, ht.eventually (gt_mem_nhds zero_lt_one),
    he'.eventually (gt_mem_nhds hε)] with i hi hvi hti hei ρ hρ
  exact ((hi ρ hρ).relative hvi hti.le).trans
    (mul_le_mul_of_nonneg_right hei.le (fraction_mem hρ hvi).1)

theorem profile (h : ∀ᶠ i in L, Bounds (Y i) (X i) (S i) (R i) (U i))
    (ht : Tendsto (fun i => (1 + 2 * U i) * (Y i / S i)) L (𝓝 0))
    (hv : ∀ᶠ i in L, 0 < V i) (he : Tendsto (fun i => Y i / S i / V i) L (𝓝 1)) :
    Tendsto (fun i => change (Y i) (X i) - fraction (R i) (V i)) L (𝓝 0) := by
  have hx := (he.const_sub 1).abs
  rw [sub_self, abs_zero] at hx
  have hd : Tendsto (fun i => fraction (R i) (Y i / S i) - fraction (R i) (V i))
      L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hx
    filter_upwards [h, hv] with i hi hvi
    exact fraction_difference (div_pos hi.base hi.mass) hvi hi.odds
  simpa only [sub_sub_sub_cancel_left, sub_zero] using hd.sub (approximation h ht)

theorem fraction_limit_iff (hv : ∀ᶠ i in L, 0 < V i) (hr : ∀ᶠ i in L, 0 ≤ R i)
    (hq : 0 ≤ q) :
    Tendsto (fun i => fraction (R i) (V i)) L (𝓝 (q / (2 + q))) ↔
      Tendsto (fun i => R i / V i) L (𝓝 q) := by
  refine ⟨fun ht => ?_, fraction_limit hv hq⟩
  have hz : 0 < 1 - q / (2 + q) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have he := (ht.const_mul 2).div (ht.const_sub 1) hz.ne'
  rw [show 2 * (q / (2 + q)) / (1 - q / (2 + q)) = q by field_simp; ring] at he
  refine he.congr' ?_
  filter_upwards [hv, hr] with i hi hri
  rw [Pi.div_apply, fraction_compl hri hi, fraction]
  field_simp

end Rati.SLT.ModelEffect
